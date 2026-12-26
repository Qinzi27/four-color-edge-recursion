// Compute the palette upper bounds. Pass --full to include width 12.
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
function certify(E,p,a,b,L,max=220){
 // Output maxima of b*pins-a*m over all heights >= L, split by residue mod p.
 const {graph:G,finals:F}=E,n=G.length,neg=-100000000;
 const newrow=()=>new Int32Array(n).fill(neg);
 let ok=Array.from({length:2},()=>new Uint8Array(n));
 // ok[r] iff current length r modulo 2 allows an eventual odd acceptance.
 for(let i=0;i<n;i++)ok[0][i]=+(F[i]>=0)
 let count=0,again=true;
 while(again){count++;again=false;for(let i=0;i<n;i++)for(let r=0;r<2;r++)if(!ok[r][i]&&G[i].some(([j])=>ok[1-r][j])){ok[r][i]=1;again=true}}
 let dp=newrow();dp[0]=0;
 let pre=[];
 for(let d=0;d<L-1;d++){
   let next=newrow(),z=neg;
   for(let i=0;i<n;i++)if(dp[i]>neg){if(F[i]>=0)z=Math.max(z,dp[i]+F[i]*b-a);
     for(let [j,c] of G[i])if(dp[i]+c*b-a>next[j])next[j]=dp[i]+c*b-a;
   }
   if(d%2===0&&d>0)pre.push([d+1,z===neg?null:(z+a*(d+1))/b]);dp=next;
 }
 let dist=Array.from({length:p},newrow);
 for(let i=0;i<n;i++)if(ok[(L-1)%2][i])dist[(L-1)%p][i]=dp[i]
 let changed=1,t=0;
 while(changed&&t<max){changed=0;t++;
 for(let r=0;r<p;r++){let O=ok[(r+1)%2],D=dist[r],B=dist[(r+1)%p];
 for(let i=0;i<n;i++)if(D[i]>neg){for(let [j,c] of G[i])if(O[j]&&D[i]+c*b-a>B[j]){B[j]=D[i]+c*b-a;changed++}}}
 }
 if(changed)throw Error('unstable');
 for(let r=0;r<p;r++)for(let i=0;i<n;i++)if(dist[r][i]>neg){
    for(let [j,c]of G[i])if(ok[(r+1)%2][j]&&dist[r][i]+b*c-a>dist[(r+1)%p][j])throw Error('potential');
 }
 let upper=[];
 for(let r=0;r<p;r+=2){let z=neg;
 for(let i=0;i<n;i++)if(F[i]>=0&&dist[r][i]>neg)z=Math.max(z,dist[r][i]+F[i]*b-a);
 upper.push(z)}
 return {n,ok:ok.map(x=>x.reduce((a,b)=>a+b)),count,t,changed,upper,pre};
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
function upper(w,K,reflect=true){
 let E=engine(w,K,850000,reflect),size=E.build();
 let args=w===3?[2,K===2?1:2,1,5]:w===6?(K===2?[6,10,3,5]:[2,4,1,5]):w===9?[2,5,1,41]:[6,22,3,13];
 let result=certify(E,...args);
 if(w===9)result.height39=special(E,39);
 return {w,K,size,result}
}
function runOne(large=false){
 for(let w of [3,6])for(let K of [2,3,4])console.log(upper(w,K));
 console.log(upper(9,2));
 let R=engine(5,2);R.build();console.log('5 x 12',special(R,12));
 if(large)console.log(upper(12,2));
}
runOne(process.argv.includes('--full'));
