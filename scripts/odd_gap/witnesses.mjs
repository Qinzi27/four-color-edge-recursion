// Check lower-bound examples on the original grid and audit edge labels independently.
// See docs/ODD_GAP-2026-12-24.md for parameters and proof details.
function board(w,j,m){
 let pair=(a,b,k)=>Array.from({length:k},()=>[a,b]).flat();
 if(w===3){
  if(j===3)return pair('1X4','4X1',(m-3)/2).concat(['1X4','.3.','...']);
  if(m===3)return ['11.','...','...'];
  let A=['.31','...'];
  for(let i=0;i<(m-3)/2;i++)A.unshift(...(i%2?['XX1','3XX']:['XX3','1XX']));
  A.unshift(m%4===1?'31.':'13.');return A;
 }
 if(w>=12&&j===3&&m>=7){
  const T={"12":["3X13X13X13X1","1X32X31X21X3","3X13XXXXXXX1","XX2.213232XX","X3131313131X","XXXXXXXXXXXX","313131313131"],"15":["3X13X13X13X13X1","1X32X31X21X31X3","3X13XXXXXXX13X1","XX2.213232X31X3","X313131313X23X1","XXXXXXXXXXX1XX3","3131313131XXX1."],"18":["3X13X13X13X13X13X1","1X31X31X31X31X31X3","3X14X14X13X13X43X1","1X31X41X41X34X31X3","3X14X34X13X41X43X1","1XXXXXXXXXXXXXXXX3",".3X131X43X4X313X1."]}[w];
  return pair(T[0],T[0].replace(/[13]/g,x=>4-x),(m-7)/2).concat(T)
 }
 if(w===12&&j===2&&m===11)return ["3X1X31X31X3.","1X3X13X13X1.","3X1X31X31X3.","1X3X13X13X1.","3X1X31X31X3.","1X3X13X13XX1","3X1X31X3.1X3","1X3X13XX13X1","3X1X3.1X31X3","1XXXX13X13X1",".3X1XXXXXXX3"];
 if(w===6||w===12){
  if(j===2||m===3){
   let q=Math.floor(m/3),r=m%3;
   let a='31'.repeat(w/2),b='13'.repeat(w/2),A=r===2?['1'+'.'.repeat(w-2)+'3','X3'+'.'.repeat(w-4)+'1X','X'+a.slice(1,-1)+'X']:[a];
   for(let i=1;i<q;i++)A.push('X'.repeat(w),b.slice(0,-1)+'X',a.slice(0,-1)+'X');
   A.push('X'.repeat(w),b);
   if(r===1)A.push('.'.repeat(w));
   return A;
  }
  if(m===5)return ['141..3','XXX41X','X1313X','XXXXXX','131313'];
  return pair('1X31X3','3X13X1',(m-7)/2).concat(['1X31X3','3X23X1','XXXXX3','1212XX','31313X','XXXXXX','131313'])
 }
 if(w===9){
  if(j===3){
    if(m===3)return ['3131313..','XXXXXXX4.','1313131..'];
    if(m===5)return ['13131313.','XXXXXXXX1','313131X2.','XXXXXXXX1','1313131X3'];
    return pair('1X31X31X3','3X13X13X1',(m-7)/2).concat(['1X31X31X3','3X13X23X1','1X32X31X3','3X21X23X1','XXXXXXXX3','12X31X2XX','.3X13X131']);
  }
  const examples={"3":["..3X1X3X1",".1XXXXXX3",".3X1X3X1."],"7":["3131.....","XXXX31313","X31XXXXXX","X1.313131","XX3131313","1XXXXXXXX",".31313131"],"13":["31313131.","XXXXXXXX3","X313131XX","X13131.31","XXXXXX313","X3131XXXX","X131.3131","XXXX31313","X31XXXXXX","X1.313131","XX3131313","1XXXXXXXX",".31313131"],"15":["13131313.","XXXXXXXX1","3131313XX","XXXXXXXX3","X313131XX","X13131.31","XXXXXX313","X3131XXXX","X131.3131","XXXX31313","X31XXXXXX","X1.313131","XX3131313","1XXXXXXXX",".31313131"],"23":[".13131313","3XXXXXXXX","XX131313X","13.13131X","313XXXXXX","XXXX1313X","1313.131X","31313XXXX","XXXXXX13X","131313.1X","3131313XX","XXXXXXXX1","X3131313.","X13131...","XXXXXX313","X3131XXXX","X131.3131","XXXX31313","X31XXXXXX","X1.313131","XX3131313","1XXXXXXXX",".31313131"]};
  if(examples[m])return examples[m];
  return pair('3X1X31X3.','1X3X13X1.',(m-5)/2).concat(['3X1X31X3.','1X3X13XX1','3X1X3.1X3','1XXXX13X1','.3X1XXXX3']);
 }
 throw Error('width')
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
function auditAll(H=49){
 let tests=0,deleted=0,states=0;
 for(let w of [3,6,9,12,15,18])for(let j of [2,3]){
  if(w>=15&&j===2)continue;
  for(let m=(j===3&&w>=12?7:3);m<=H;m+=2){
    const A=board(w,j,m);
    if(A.length!==m||A.some(s=>s.length!==w||/[^.X1234]/.test(s)))throw Error('size');
    let q=Math.floor(m/3),r=m%3;
    let p=j===2?
      (w===3?(m===3?2:m+1):w===9?(m===3?10:5*m-3+({7:2,13:4,15:2,23:2}[m]||0)):
       2*(w-1)*q+2+2*(r===2)+2*(w===12&&m===11)):
      (w===3?2*m-3:w===6?(m===3?12:4*m-4):w===9?(m===3?15:m===5?25:6*m-6):2*w*(m-1)/3+1);
    const z=check(A);
    if(z.p!==p||z.bad.length||new Set(A.join('').replace(/[.X]/g,'')).size>j)throw Error([m,w,j,z.bad]);
    if(p>2&&treeAudit(A)[0]!==p)throw Error('tree');
    tests++;deleted+=p;states+=z.nodes
  }
 }
 return {tests,deleted,states}
}
console.log(auditAll());
