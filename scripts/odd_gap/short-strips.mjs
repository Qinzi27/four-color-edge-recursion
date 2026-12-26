// Verify the rotated short strips at widths 12, 15 and 18.
// See docs/ODD_GAP-2026-12-24.md for parameters and proof details.
function engine(w,K,cap=160000,reflect=true){
const pal=K==2?[0,1]:K==3?[0,1,2]:[0,1,3];
const code=c=>2+pal.indexOf(c), col=v=>v===0?3:v<8?pal[(v-2)%3]:v&3;
const reduced=v=>v<8?v:8+(v&3);
let opt=Array.from({length:12},()=>Array.from({length:12},()=>[]));
for(let a=0;a<12;a++)for(let b=0;b<12;b++){
const t=opt[a][b];
if(a<5||a>=8){
if(a<8&&b<8)t.push([1,1]);
for(let p of pal)if([a,b].every(v=>v===1||(v>=8?col(v)===p:col(v)!==p)))t.push([code(p)+(a>=8||b>=8?0:3),code(p)]);
}
if(a!==1&&b!==1&&col(a)!==col(b)){
let e=[0,1,2,3].filter(c=>c!==col(a)&&c!==col(b));
t.push([8+e[0],8+e[1]],[8+e[1],8+e[0]]);
}
}
// Optional lookahead for width 12. Track horizontal outputs of one possible future row.
const use=w>9, cache=opt.map(()=>new Map());
function step(v,mask){
 const a=reduced(v),pool=cache[a];if(pool.has(mask))return pool.get(mask);
 let z=0;for(let m=mask;m;m&=m-1){
 const k=31-Math.clz32(m&-m);
 for(const [d,r]of opt[a][k&15]){
  const cross=a>=8&&d>=8;
  if(cross&&(k&16))continue;
  z|=1<<(r+(cross?16:0))
 }}
 pool.set(mask,z);return z;
}
const east=(2+4+8+2048)*65537;
const keys=[],graph=[],finals=[],id=new Map();
const map=(v)=>{let u=id.get(v);if(u===undefined){u=keys.length;if(u>=cap)throw Error('limit '+u);keys.push(v);id.set(v,u);}return u};
if(use&&(w!==12||K!==2))throw Error('unsupported');
let init=map(0),absorber=map(-1);
function norm(a,m,dir,detail=false,need=[]){
 let next=8,ct=0,z=0,cm=[-1,-1,K==3?-1:2,3],g=[];
 for(let i=0;i<w;i++){
 let v=a[dir?w-1-i:i];
 if(v>=2){
 let c=col(v);
 if(cm[c]<0)cm[c]=ct++;
 if(v>=8){let h=m[v>>2];if(!g[h]){g[h]=next;next+=4}v=g[h]+cm[c]}
 else v=code(cm[c])+(v>=5?3:0);
 }
 z=z*32+v;
 if(use&&i===5){var head=z;z=0}
 }
 if(K==3){
  for(let j=0;j<w;j++){
   let req=need[dir?w-1-j:j];if(req!=null&&cm[req]<0)cm[req]=ct++;
   z=4*z+(req==null?0:1+cm[req]);
  }
 }
 if(use)z=BigInt(head)*1073741824n+BigInt(z);
 if(detail){for(let i=0;i<3;i++)if(cm[i]<0)cm[i]=ct++;return {z,cm,dir}}
 return z;
}
const lesser=(a,b)=>a<b?a:b;
const enc=(a,m,need)=>reflect?lesser(norm(a,m,0,false,need),norm(a,m,1,false,need)):norm(a,m,0,false,need);
const decode=key=>{let arr=Array(w);let head;
if(use){let x=BigInt(key);head=Number(x>>30n);key=Number(x&1073741823n)}for(let i=w-1;i>=0;i--){if(use&&i===5)key=head;arr[i]=key%32;key=Math.floor(key/32)}return arr};
function extend(s,debug=false){
 if(s===absorber)return {edges:new Map([[absorber,0]]),finish:0}
 let key=keys[s],want=[],tree=0;
 if(K==3)for(let x=w-1;x>=0;x--){want[x]=(key%4)-1;key=Math.floor(key/4)}
 let top=decode(key);
 for(let x of top)if(x>=8)tree|=1<<(x>>2);
 let row=Array(w).fill(0),R=new Map(),finish=-1,dbg=[];
 function rec(i,b,m,mt,cost,validBottom,h=1){
  if(i==w){
    let cont=!use||!!(step(row[w-1],h)&east);
    if(!cont&&!validBottom)return;
    let components=0;
    for(let t of row)if(t>=8)components|=1<<m[t>>2];
    let z=0;for(let u=tree;u;u&=u-1)z|=1<<m[31-Math.clz32(u&-u)];
    let target,need=[];
 if(K===3){
 for(let x=0;x<w;x++)if(row[x]>=2&&row[x]<8){
 if(want[x]>=0&&want[x]!==col(row[x]))return;
 let c=-1;for(let t of [top[x],row[x-1],row[x+1]])if(t>=2&&t<8){
 if(c>=0&&col(t)!=c){
 if(x===0||x===w-1||s===0)return;
 validBottom=false;
 }
 c=col(t)
 }
 if((x===0||x===w-1||s===0)&&c>=0)need[x]=c;
 }
 }
    if(z&~components){
      if(components||z&(z-1)||row.some(v=>v>=5&&v<8))return;
      target=absorber;
    }else target=cont?map(enc(row,m,need)):-1;
    if(target>=0&&cost>(R.get(target)??-1))R.set(target,cost);
    let bottom=validBottom&&(components||z)&&!(components&(components-1))&&!row.some(v=>v>=5&&v<8);
    if(bottom)finish=Math.max(finish,cost);
    if(debug)dbg.push({need,row:row.slice(),m:m.slice(),cost,bottom,target});
    return;
  }
  let up=top[i],left=i?row[i-1]:0;
  for(let [d,r] of opt[reduced(up)][b]){
    if(i==w-1&&(d>=8?r!=11:d>=2&&col(d)==3))continue;
    let t=d>=8,ok=validBottom&&(t?d==11:d===1||col(d)!==3);
    if(!t){
      row[i]=d;let hh=use&&i?step(left,h):h;
      if(hh||ok)rec(i+1,r,m,mt,cost+(d>=2),ok,hh);continue;
    }
    let u=up<8?0:m[up>>2],l=left<8?0:m[left>>2],tag=u||l||mt,mm=m;
    if(l&&l==u)continue;
    if(l&&u){mm=m.slice();for(let j=2;j<mt;j++)if(mm[j]==l)mm[j]=u}
    row[i]=4*tag+(d&3);
    if(left>=5&&left<8)row[i-1]-=3;
    let hh=use&&i?step(row[i-1],h):h;
    if(hh||ok)rec(i+1,r,mm,mt+(!u&&!l),cost,ok,hh);
    if(i)row[i-1]=left;
  }
 }
 rec(0,0,Array.from({length:2*w+3},(_,i)=>i),2+Math.ceil(w/2),0,true);
 return {edges:R,finish,dbg}
}
function build(){
 let E=0;
 for(let i=0;i<keys.length;i++){const {edges,finish}=extend(i);graph[i]=Array.from(edges);finals[i]=finish;E+=edges.size}
 return [keys.length,E]
}
return {build,keys,graph,finals,extend,norm,decode};
}
function special(E,m){
 const {graph:G,finals:F,keys,decode,extend,norm}=E,n=G.length,neg=-1e8;
 // reverse reachability per number of remaining rows
 let live=[null,F.map(x=>x>=0)];
 for(let r=2;r<=m;r++)live.push(G.map(A=>A.some(([j])=>live[r-1][j])));
 let dp=new Map([[0,0]]),best=-1,cache=new Map();
 for(let r=m;r>0;r--){
 let next=new Map();
 for(let [id,D] of dp){
   let s=Math.floor(id/9),a=id%3,b=Math.floor(id/3)%3;
   if(s===1){best=Math.max(best,D);continue}
   let T=decode(keys[s]);
   if(!cache.has(s))cache.set(s,extend(s,true).dbg);
   for(let d of cache.get(s)){
    let j=d.target;if(r>1?!live[r-1][j]:!d.bottom)continue;
    let R=d.row;
    function flag(x,y,f){
      let pin=v=>v>=2&&v<8,diff=(v,w)=>pin(v)&&pin(w)&&(v-w)%3!==0;
      if(f===2&&diff(T[y],R[x]))return -1;
      if(R[x]!==1||!pin(R[y]))return 0;
      if(f===1)return 2;
      return diff(T[x],R[y])?1:0
    }
    let u=flag(0,1,a),v=flag(T.length-1,T.length-2,b);if(u<0||v<0)continue;
    let q=D+d.cost;
    if(r===1||j===1){best=Math.max(best,q);continue}
    let f0=norm(R,d.m,0,false,d.need),f1=norm(R,d.m,1,false,d.need);
    for(let dir of [0,1])if((dir?f1:f0)===keys[j]){
      let k=j*9+(dir?v+3*u:u+3*v);
      if((next.get(k)??neg)<q)next.set(k,q)
    }
   }
 }
 dp=next;
 }
 return best
}
function check(board, maxnodes=200000){
const n=board[0].length,m=board.length,G=board.join(''),N=G.length;
let adj=Array.from(G,(_,i)=>[i<n?-1:i-n,i%n?i-1:-1,i%n==n-1?-1:i+1,i+n].filter(x=>x>=0&&x<N)),constraints=Array.from(G,(c,i)=>adj[i].length<4?13:15),p=Array.from(G,(c,i)=>+c?i:-1).filter(i=>i>=0);
let nodes=0;
function dfs(d,q){if(++nodes>maxnodes)throw Error('budget');while(q.length){let i=q.pop();if(!d[i])return false;for(let j of adj[i])if(d[i]&d[j]){d[j]&=~d[i];if(!(d[j]&(d[j]-1)))q.push(j)}}
let i=d.findIndex(z=>z&(z-1));if(i<0)return d;
for(let a=d[i];a;a&=a-1){let b=d.slice();b[i]=a&-a;let r=dfs(b,[i]);if(r)return r}
return false}
let bad=[];for(let z of [-1,...p]){
let d=constraints.slice(),q=[];for(let i of p)if(i!=z){d[i]&=1<<(G[i]-1);q.push(i)}
let ans=dfs(d,q);
if(ans)for(let i=0;i<N;i++)if(!(constraints[i]&ans[i])||(+G[i]&&i!=z&&ans[i]!=(1<<(G[i]-1)))||adj[i].some(j=>ans[i]==ans[j]))throw Error('invalid witness');
if(!!ans===(z==-1))bad.push(z)}
return {p:p.length,bad,nodes}
}
function treeAudit(A,verbose=false){
 const w=A[0].length,S=A.join(''),n=S.length;
 const nb=i=>[i<w?-1:i-w,i%w===w-1?-1:i+1,i+w>=n?-1:i+w,i%w?i-1:-1];
 let g=Array.from(S,(_,i)=>nb(i)),T=g.map((_,i)=>i).filter(i=>S[i]==='X');
 let degree=i=>g[i].filter(j=>S[j]==='X').length;
 let p=0;
 for(let i=0;i<n;i++)if(+S[i]){
   p++;if(!degree(i)||g[i].some(j=>(j<0?'2':S[j])===S[i]))throw Error('pin')
 }
 let l=Array(n),seen=new Set();
 function visit(i,prev){
  if(seen.has(i))throw Error('cycle');seen.add(i);
  let row=g[i].map(j=>j<0?2:j===prev?0:S[j]==='X'?visit(j,i):+S[j]);
  let left=[1,2,3,4].filter(z=>!row.includes(z));
  if(left.length!==+(prev>=0))throw Error('label');
  l[i]=row.map(z=>z||left[0]).join('');return left[0]
 }
 visit(T[0],-1);
 if(seen.size!==T.length)throw Error('component')
 if(verbose)return T.map(x=>[x,l[x]]);
 return [p,T.length,n-p-T.length]
}
function shortCases(){
 const boards={"3,12":[["1X3","3X1","1X3","3X1","1X3","3X1","1X3","3X1","1X3","3X1","1X3","3X1"],["1X3","3X1","1X3","3X1","1X3","3X1","1X3","3X1","1X3","3X1","1X3","3X1"]],"3,15":[["...","13.","XX1","3XX","XX3","1XX","XX1","3XX","XX3","1XX","XX1","3XX","XX3","1XX",".31"],["1X4","4X1","1X4","4X1","1X4","4X1","1X4","4X1","1X4","4X1","1X4","4X1","1X4",".3.","..."]],"3,18":[["1X3","3X1","1X3","3X1","1X3","3X1","1X3","3X1","1X3","3X1","1X3","3X1","1X3","3X1","1X3","3X1","1X3","3X1"],["1X3","3X1","1X3","3X1","1X3","3X1","1X3","3X1","1X3","3X1","1X3","3X1","1X3","3X1","1X3","3X1","1X3","3X1"]],"5,12":[["1XXX1",".31X3","..3X1","..1X3","..3X1","..1X3","..3X1","..1X3","..3X1","..1X3",".13X1","3XXX3"],["3X4X3","4X3X4","3X4X3","4X3X4","3X4X3","4X3X4","3X4X3","4X3X4","3X4X3","XX3X4","1X4X3","4XXX4"]],"5,15":[["31...","XX313","1XXXX",".313X","..31X","31XXX","XXX31","X31..","X131.","XXXX3","131XX","31.3X","XX31X","1XXXX",".3131"],[".3.31","1X2XX","3XXX3","1X3X1","3X1X3","1X3X1","3X1X3","1X3X1","3X1X3","1X3X1","3X1X3","1X3X1","3X1X3","1X3X1","3X1X3"]],"5,18":[["3131.","XXXX3","131XX","31.3X","XX31X","1XXXX",".313X","..31X","31XXX","XXX31","X31..","X131.","XXXX3","131XX","31.3X","XX31X","1XXXX",".3131"],["3X4X3","4X3X4","3X4X3","4X3X4","3X4X3","4X3X4","3X4X3","4X3X4","3X4X3","4X3X4","3X4X3","4X3X4","3X4X3","4X3X4","3X4X3","XX3X4","1X4X3","4XXX4"]],"7,12":[[".1X31X3",".3X13X1",".1X31X3",".3X13X1",".1X31X3",".3X13X1",".1X31X3",".3X13X1",".1X31X3",".3X13X1",".1X31X3",".3XXXX1"],["1XXX131","3X1XXXX","1X32X13","3X13X21","1X32XXX","3X13X13","1X31X31","3X12XXX","1X3.323","3X12131","1X3XXXX","3XXX313"]],"7,15":[["3X13X1.","1X31X3.","3X13X1.","1X31X3.","3X13X1.","1X31X3.","3X13X1.","1X31X3.","3X13X1.","1X31X3.","3X13X1.","1X31XX3","3X1.3X1","1XX31X3",".3XXXX1"],["131XXX1","XXXX1X3","31X23X1","12X31X3","XXX23X1","31X31X3","13X13X1","XXX21X3","32X13X1","1XX21X3","3X1.3X1","1X32XX3","3X13X21","1X32XXX","3X13X13"]],"7,18":[[".1X31X3",".3X13X1",".1X31X3",".3X13X1",".1X31X3",".3X13X1",".1X31X3",".3X13X1",".1X31X3",".3X13X1",".1X31X3",".3X13X1",".1X31X3",".3X13X1",".1X31X3",".3X13X1",".1X31X3",".3XXXX1"],["1X31X31","3X12XXX","1X31X23","3X12X1.","1X31X23","3X13XXX","1X31X31","3X13X13","1X31XXX","3X13X21","1X32X3.","3X13X1.","1X31X31","3X12XXX","1X31X23","3X12X31","1X3XXXX","3XXX313"]]};
 for(let m of [3,5,7]){
  let upper=[[],[],[]];
  for(let K of [2,3,4]){
    const E=engine(m,K);E.build();
    let a=new Int32Array(E.keys.length).fill(-1000000);a[0]=0;
    for(let n=1;n<=18;n++){
      let b=new Int32Array(a.length).fill(-1000000),z=0;
      for(let i=0;i<a.length;i++)if(a[i]>=0){
        if(E.finals[i]>=0)z=Math.max(z,a[i]+E.finals[i]);
        for(let [j,c] of E.graph[i])b[j]=Math.max(b[j],a[i]+c)
      }
      if(n>=12&&n%3===0){
        if(m===5&&n===12&&K===2)z=special(E,n);
        upper[K-2].push(z)
      }
      a=b;
    }
  }
  for(let n of [12,15,18]){
    let k=n/3-4,p=upper[0][k],q=Math.max(upper[1][k],upper[2][k]);
    for(let j=2;j<=3;j++){
      let A=boards[[m,n]][j-2];
      if(A.length!==n||A.some(s=>s.length!==m)||new Set(A.join('').replace(/[.X]/g,'')).size>j)throw Error('dimensions');
      let D=check(A);
      if(D.bad.length||D.p!==(j===2?p:q)||treeAudit(A)[0]!==D.p)throw Error('proof failed')
    }
    console.log([m,n,p,q,q-p])
  }
 }
}
shortCases();
const A=["313131313131313131","XXXXXXXXXXXXXXXXXX","13131313131313131X","31313131313131313X","XXXXXXXXXXXXXXXXXX","13131313131313131X","31313131313131313X","XXXXXXXXXXXXXXXXXX","131313131313131313"];
console.log(treeAudit(A),check(A));
