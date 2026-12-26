// Check the width-12 geometry and the even-height width-9 bound.
// See docs/ODD_GAP-2026-12-24.md for parameters and proof details.
function shapes(n,limit=500000,edgeLimit=42000000,odd=true){
 const N=1<<n,M=N-1,ends=(N>>1)|1,bit=x=>31-Math.clz32(x&-x);
 const pop=new Uint8Array(N),adj=new Int32Array(N),cost=new Int32Array(N),runs=[],grp=[];
 for(let x=0;x<N;x++){
 pop[x]=x?1+pop[x&(x-1)]:0;
 adj[x]=((x<<1)|(x>>1))&M&~x;
 const v=[];for(let h=x;h;){let b=h&-h,q=(h^(h+b))&h;v.push(q);h^=q}
 runs.push(v)
 cost[x]=pop[x&ends]+pop[(x<<1)&(x>>1)&~x];
 }
 const keymap=new Map(),states=[],G=[],F=[],beg=[];
 function get(X,covered,parts,done){
  let s=X+N*covered,p=N*N;
  for(let t of parts){s+=p*(bit(t)+1);p*=16}
  if(done)s+=p*15;
  let id=keymap.get(s);
  if(id==null){
   id=states.length;if(id>=limit)throw Error('shape cap');
   keymap.set(s,id);states.push({X,covered,parts,done});
  }return id;
 }
 // parts is list by run, containing bitset for whole component on row.
 for(let X=0;X<N;X++)if(!(X&ends)){
 const a=get(X,adj[X],runs[X],0);beg.push([a,cost[X]+pop[X]])
 }
 let count=0,saved=new Map()
 for(let i=0;i<states.length;i++){
 let {X,covered,parts,done}=states[i],hd=0,ps=[],l=0;
 let groups=new Set(parts);
 F[i]=(!(X&ends)&&(groups.size===1||done))?pop[X]+2*pop[M&~(X|covered)]:1e6;
 let rem=M&~(X|covered);
 let out=[],code=X+N*(+!!done);for(let t of parts)code=code*16+bit(t)+1;
 code=code*8+parts.length;if(saved.has(code)){G.push(saved.get(code));continue}
 for(let Y=0;Y<(done?1:N);Y++){
  let B=X&Y;
  if((B&(B>>1))||(X&&Y&&!B))continue;
  if(!Y&&groups.size>1)continue;
  let next=runs[Y].slice(),ok=true;
  if(B)for(let group of groups){
    let cross=group&B;
    if(!cross){ok=false;break}
    let joined=0;
    while(cross){
     let low=cross&-cross;
     if(joined&low){ok=false;break}
     for(let t of next)if(t&low){joined|=t;break}
     cross^=low;
    }
    if(!ok)break;
    for(let j=0;j<next.length;j++)if(next[j]&joined)next[j]=joined
  }
  if(!ok)continue;
  let c=cost[Y]+pop[X&adj[Y]];
  let target=get(Y,adj[Y]|(X&~Y),next,done||X&&!Y);
  out.push(target*64+c);if(++count>=edgeLimit)throw Error('edge cap '+i+'/'+states.length)
 }
 let ord=Int32Array.from(out);G.push(ord);saved.set(code,ord)
 }
 const xs=Int32Array.from(states,t=>t.X),cov=Int32Array.from(states,t=>t.covered),rem=Int32Array.from(states,t=>M&~(t.X|t.covered));
 let S=states.length,back=new Int32Array(2*S).fill(1e6),pre=new Int32Array(2*S).fill(1e6);
 for(let [j,d]of beg)pre[(odd?S:0)+j]=d;
 for(let i=0;i<S;i++)back[i]=F[i];
 let update=1,it=0;while(update){
  update=0;it++;
  for(let i=0;i<S;i++){
   for(let e of G[i]){let j=e>>6,Y=xs[j],c=(e&63)+pop[cov[i]&Y]+2*pop[rem[i]&~Y];
    if(back[i]>back[j+S]+c){back[i]=back[j+S]+c;update++}
    if(back[i+S]>back[j]+c){back[i+S]=back[j]+c;update++}
    if(pre[j]>pre[i+S]+c){pre[j]=pre[i+S]+c;update++}
    if(pre[j+S]>pre[i]+c){pre[j+S]=pre[i]+c;update++}
   }
  }
 }
 for(let i=0;i<S;i++){
   let q=[];for(let e of G[i]){let j=e>>6,Y=xs[j],c=(e&63)+pop[cov[i]&Y]+2*pop[rem[i]&~Y];
     if(Math.min(pre[i]+back[j],pre[i+S]+back[j+S])+c<=20)q.push(j*64+c);
   }G[i]=Int32Array.from(q)
 }
 function census(C){let H=0,E=0;
 for(let i=0;i<2*S;i++)if(pre[i]+back[(i+S)%(2*S)]<=C){
 H++;for(let e of G[i%S])if(pre[i]+(e&63)+back[(e>>6)+(i>=S?S:0)]<=C)E++;
 }
 return {C,H,E}}
 return {states,G,F,beg,S,back,pre,count,it,census,pop,adj}
}
function compress(a,M,odd=true){
 let {G,S,F,beg,states,back,pre,pop}=a,ok=j=>pre[j]+back[(j+S)%(2*S)]<=M
 let ids=Array.from({length:2*S},(_,i)=>i).filter(ok),map=new Map(ids.map((i,j)=>[i,j]));
 let nodes=ids.map(i=>{let r=i%S;return {x:states[r].X,b:back[(i+S)%(2*S)],f:i>=S?F[r]:1e6,d:pre[i],e:Array.from(G[r]).filter(z=>pre[i]+(z&63)+back[(z>>6)+(i>=S?S:0)]<=M).map(z=>[map.get((z>>6)+(i<S?S:0)),z&63])}});
 return {nodes,B:beg.filter(([j,c])=>c+back[j+(odd?0:S)]<=M).map(([j,c])=>[map.get(j+(odd?S:0)),c]),M}
}
function labelled(z,n,K,H=60,M=z.M,save=false,limit=850000,odd=true){
 const {nodes:N,B}=z,pal=K===3?[0,1,2]:K===4?[0,1,3]:[0,1];
 const dirs=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>[0,1,2,3].filter(x=>x!==i&&x!==j)));
 const A=Array(n).fill(9),m0=Array(n).fill(-1),hist=[],ans=[],samples=[],sizes=[];
 let cur=new Map();
 for(let [i,c] of B)if(c+N[i].b<=M)cur.set(i,{i,c,a:A,need:m0});
 for(let h=1;h<=H;h++){
   let best=M+1,win=null,next=new Map();
   function add(P,j,c,row,req){
     const cm=[-1,-1,K===3?-1:2,3];let t=0,key=0;
     const a=row.map(x=>{if(x===8)return x;let y=x&3;if(cm[y]<0)cm[y]=t++;return (x&4)+cm[y]});
     const need=req.map(y=>{if(y<0)return -1;if(cm[y]<0)cm[y]=t++;return cm[y]});
     for(let x of a)key=key*9+x;
     let id=j+'_'+key+'_'+need.map(x=>x+1).join('');
     let u=next.get(id);if(u&&u.c<=c)return;
     if(save)for(let i=0;i<3;i++)if(cm[i]<0)cm[i]=t++;
     next.set(id,save?{i:j,c,a,need,par:P,cm}:{i:j,c,a,need});
     if(next.size>limit)throw Error('limit '+h);
   }
   for(let P of cur.values()){
    let {i,c,a,need}=P,Y=N[i].x,X=0;
    for(let k=0;k<n;k++)if(a[k]>=4&&a[k]<8)X|=1<<k;
    const mask=(X|(Y<<1)|(Y>>1))&~Y, m=new Map();
    function tryRow(v,d,last){
     const T=mask|v,row=Array(n),req=Array(n).fill(-1);
     function rec(k,left){
      if(k===n){
       if(K===3){
        for(let b=0;b<n;b++)if(row[b]<4){
          if(need[b]>=0&&need[b]!==row[b])return;
          if(b===0||b===n-1||h===1||last){
           let r=-1;
           for(let u of [a[b],row[b-1],row[b+1]])if(u<4){if(r>=0&&r!==u)return;r=u}
           req[b]=r;
          }
        }
       }
       if(last){if(c+d<best){best=c+d;if(save)win={par:P,a:row.slice()}}}
       else for(let [j,b]of m.get(v))add(P,j,c+b,row,req);
       return
      }
      let up=a[k],right=k===n-1;
      if(Y&(1<<k)){
       let u=up===9?3:up&3,l=left===9?3:left&3;
       if(up===8||left===8||u===l)return;
       let e=dirs[u][l];
       for(let b=0;b<2;b++){
        if(last&&e[b]!==3||right&&e[1-b]!==3)continue;
        row[k]=4+e[b];rec(k+1,4+e[1-b]);
       }
      }else if(T&(1<<k)){
        for(let p of pal){
         if((last||right)&&p===3)continue;
         if((up===9?p===3:up<4?up===p:up<8&&(up&3)!==p)||(left===9?p===3:left<4?left===p:left<8&&(left&3)!==p))continue;
         row[k]=p;rec(k+1,p)
        }
      }else{row[k]=8;rec(k+1,8)}
     }
     rec(0,9);
    }
    if(h>1&&c+N[i].f<best)tryRow(0,N[i].f,true);
    for(let [j,b]of N[i].e)if(c+b+N[j].b<=M){
      let v=N[j].x;if(!m.has(v))m.set(v,[]);m.get(v).push([j,b]);
    }
    for(let v of m.keys())tryRow(v,0,false)
   }
   if(save&&win){
     let cm=[0,1,2,3],rows=[];
     for(let u=win;u.par;u=u.par){
       rows.push(u.a.map(t=>t===8?'.':t>=4?'X':'1342'[cm[t]]).join(''));
       if(u.cm)cm=u.cm.map(x=>cm[x]);
     }
     samples[h]=rows.reverse();
   }
   sizes.push(next.size);
   if(h%2===Number(odd))ans.push(best>M?null:(2*n*h+2-best)/3);
   let old=hist[(h-1)%2];if(old&&next.size===old.size&&Array.from(next).every(([k,v])=>old.get(k)===v.c))return {K,h,ans,sizes,samples,cycle:2};
   hist[(h-1)%2]=new Map([...next].map(([k,v])=>[k,v.c]));cur=next;
 }
 return {K,ans,sizes,samples}
}
function longStrip(z,n,K,H=60,M=z.M,save=false,limit=850000){
 const {nodes:N,B}=z,pal=K===3?[0,1,2]:K===4?[0,1,3]:[0,1];
 const dirs=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>[0,1,2,3].filter(x=>x!==i&&x!==j)));
 const A=Array(n).fill(9),m0=Array(n).fill(-1),hist=[],ans=[],samples=[],sizes=[];
 let cur=new Map(),R=[N.map(t=>t.b)];
 // Only need heights >= 11: include lower bound for compulsory continuations.
 for(let i=1;i<=10;i++)R.push(N.map(t=>{let d=1e6;for(let [a,c]of t.e)d=Math.min(d,c+R[i-1][a]);return d}));

 for(let [i,c] of B)if(c+R[10][i]<=M)cur.set(i,{i,c,a:A,need:m0});
 for(let h=1;h<=H;h++){
   let best=M+1,win=null,next=new Map();
   function add(P,j,c,row,req){
     const x=N[j].x,miss=K===4?2:3;let prev=-1;
     for(let u=0;u<n;u++){
        let z=row[u];
        if(z>=4&&z<8&&!(x&(1<<u))){
          let p=z&3;
          if(p===miss||p===prev||p===3&&(u===0||u===n-1))return;
          prev=p;
        }else prev=-1;
        if((x&(1<<u))&&z!==8&&(z&3)===3&&(u===0||u===n-1))return;
     }
     const cm=[-1,-1,K===3?-1:2,3];let t=0,key=0;
     const a=row.map(x=>{if(x===8)return x;let y=x&3;if(cm[y]<0)cm[y]=t++;return (x&4)+cm[y]});
     const need=req.map(y=>{if(y<0)return -1;if(cm[y]<0)cm[y]=t++;return cm[y]});
     for(let x of a)key=key*9+x;
     let id=j+'_'+key+'_'+need.map(x=>x+1).join('');
     let u=next.get(id);if(u&&u.c<=c)return;
     if(save)for(let i=0;i<3;i++)if(cm[i]<0)cm[i]=t++;
     next.set(id,save?{i:j,c,a,need,par:P,cm}:{i:j,c,a,need});
     if(next.size>limit)throw Error('limit '+h);
   }
   for(let P of cur.values()){
    let {i,c,a,need}=P,Y=N[i].x,X=0;
    for(let k=0;k<n;k++)if(a[k]>=4&&a[k]<8)X|=1<<k;
    const mask=(X|(Y<<1)|(Y>>1))&~Y, m=new Map();
    function tryRow(v,d,last){
     const T=mask|v,row=Array(n),req=Array(n).fill(-1);
     function rec(k,left){
      if(k===n){
       if(K===3){
        for(let b=0;b<n;b++)if(row[b]<4){
          if(need[b]>=0&&need[b]!==row[b])return;
          if(b===0||b===n-1||h===1||last){
           let r=-1;
           for(let u of [a[b],row[b-1],row[b+1]])if(u<4){if(r>=0&&r!==u)return;r=u}
           req[b]=r;
          }
        }
       }
       if(last){if(c+d<best){best=c+d;if(save)win={par:P,a:row.slice()}}}
       else for(let [j,b]of m.get(v))add(P,j,c+b,row,req);
       return
      }
      let up=a[k],right=k===n-1;
      if(Y&(1<<k)){
       let u=up===9?3:up&3,l=left===9?3:left&3;
       if(up===8||left===8||u===l)return;
       let e=dirs[u][l];
       for(let b=0;b<2;b++){
        if(last&&e[b]!==3||right&&e[1-b]!==3)continue;
        row[k]=4+e[b];rec(k+1,4+e[1-b]);
       }
      }else if(T&(1<<k)){
        for(let p of pal){
         if((last||right)&&p===3)continue;
         if((up===9?p===3:up<4?up===p:up<8&&(up&3)!==p)||(left===9?p===3:left<4?left===p:left<8&&(left&3)!==p))continue;
         row[k]=p;rec(k+1,p)
        }
      }else{row[k]=8;rec(k+1,8)}
     }
     rec(0,9);
    }
    if(h>=11&&c+N[i].f<best)tryRow(0,N[i].f,true);
    for(let [j,b]of N[i].e)if(c+b+R[Math.max(0,10-h)][j]<=M){
      let v=N[j].x;if(!m.has(v))m.set(v,[]);m.get(v).push([j,b]);
    }
    for(let v of m.keys())tryRow(v,0,false)
   }
   if(save&&win){
     let cm=[0,1,2,3],rows=[];
     for(let u=win;u.par;u=u.par){
       rows.push(u.a.map(t=>t===8?'.':t>=4?'X':'1342'[cm[t]]).join(''));
       if(u.cm)cm=u.cm.map(x=>cm[x]);
     }
     samples[h]=rows.reverse();
   }
   sizes.push(next.size);
   if(h%2===1)ans.push(best>M?null:(2*n*h+2-best)/3);
   let old=hist[(h-1)%2];if(h>=12&&old&&next.size===old.size&&Array.from(next).every(([k,v])=>old.get(k)===v.c))return {K,h,ans,sizes,samples,cycle:2};
   hist[(h-1)%2]=new Map([...next].map(([k,v])=>[k,v.c]));cur=next;
 }
 return {K,ans,sizes,samples}
}
function finish12(z){
  for(let K of [3,4]){
    let s=labelled(z,12,K,15,11);
    if(s.cycle!==2||s.h!==5||s.sizes[2]!==0)throw Error('C=11');
    let t=longStrip(z,12,K,35,20,false,1250000);
    if(t.cycle!==2||t.ans.some(x=>x!==null))throw Error('C=20');
    console.log(K,s.sizes,t.sizes,t.h);
  }
}
function wideGeometry(){
 let G=shapes(12);console.log(G.S,G.count,G.it,G.census(20));
 return compress(G,20)
}
function nineByEighteen(){
 const z=compress(shapes(9,500000,42000000,false),11,false);
 for(let K of [3,4]){
   let a=labelled(z,9,K,18,11,false,850000,false);
   if(a.cycle!==2||a.h!==8||a.ans.some(x=>x!==null))throw Error('even upper');
   console.log('9 x 18',K,a.sizes)
 }
}
nineByEighteen();
finish12(wideGeometry());
