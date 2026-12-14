'use strict';
function replay(){
 const abs=x=>x<0n?-x:x;
 function gcd(a,b){a=abs(a);b=abs(b);while(b!==0n){[a,b]=[b,a%b]}return a}
 function q(a,b=1n){a=BigInt(a);b=BigInt(b);if(b===0n)throw Error("zero denominator");if(b<0n){a=-a;b=-b}const d=gcd(a,b);return [a/d,b/d]}
 const z=q(0),o=q(1),add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>q(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a);
 const isz=a=>a[0]===0n, max=(a,b)=>le(a,b)?b:a;
 const pow=(a,n)=>q(a[0]**BigInt(n),a[1]**BigInt(n));
 const zeros=(n,m)=>Array.from({length:n},()=>Array(m).fill(z));
 const eye=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?o:z));
 const trans=A=>Array.from({length:A[0]?.length||0},(_,j)=>A.map(row=>row[j]));
 const mm=(A,B)=>A.map(row=>Array.from({length:B[0]?.length||0},(_,j)=>row.reduce((v,a,k)=>add(v,mul(a,B[k][j])),z)));
 const ma=(A,B)=>A.map((row,i)=>row.map((v,j)=>add(v,B[i][j])));
 const ms=(A,B)=>A.map((row,i)=>row.map((v,j)=>sub(v,B[i][j])));
 const scale=(A,x)=>A.map(row=>row.map(a=>mul(a,x)));
 const trace=A=>A.reduce((v,row,i)=>add(v,row[i]),z);
 function det(A){
  const n=A.length,B=A.map(row=>row.slice());let d=o;
  for(let i=0;i<n;i++){
   let j=i;while(j<n&&isz(B[j][i]))j++;if(j===n)return z;
   if(j!==i){[B[i],B[j]]=[B[j],B[i]];d=neg(d)}
   const pivot=B[i][i];d=mul(d,pivot);
   for(let k=i+1;k<n;k++){const t=div(B[k][i],pivot);for(let l=i+1;l<n;l++)B[k][l]=sub(B[k][l],mul(t,B[i][l]));B[k][i]=z;}
  }return d;
 }
 function solve(A,B){
  const n=A.length,L=B[0].length,C=A.map((row,i)=>row.concat(B[i]));
  for(let i=0;i<n;i++){
   let j=i;while(j<n&&isz(C[j][i]))j++;if(j===n)throw Error("singular");
   [C[i],C[j]]=[C[j],C[i]];
   const p=C[i][i];for(let k=i;k<n+L;k++)C[i][k]=div(C[i][k],p);
   for(let j=0;j<n;j++)if(j!==i){let t=C[j][i];for(let k=i;k<n+L;k++)C[j][k]=sub(C[j][k],mul(t,C[i][k]));}
  }return C.map(row=>row.slice(n));
 }
 const inv=A=>solve(A,eye(A.length));
 function conv(a,b){let c=Array(a.length+b.length-1).fill(z);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=add(c[i+j],mul(a[i],b[j]));return c}
 function gram(a,L){
  const r=Array.from({length:L},(_,d)=>{let s=z;for(let k=0;k+d<a.length;k++)s=add(s,mul(a[k],a[k+d]));return s});
  return Array.from({length:L},(_,i)=>Array.from({length:L},(_,j)=>r[Math.abs(i-j)]));
 }
 function evalp(a,b){return a.reduceRight((s,c)=>add(mul(s,b),c),z)}
 function companion(p){
  const m=p.length-1,T=zeros(m,m);
  for(let j=0;j<m-1;j++)T[j+1][j]=o;
  for(let j=0;j<m;j++)T[j][m-1]=neg(p[j]);
  return T;
 }
 function matrixEval(a,T){let H=zeros(T.length,T.length),I=eye(T.length);for(let j=a.length-1;j>=0;j--)H=ma(mm(T,H),scale(I,a[j]));return H}
 function quotientColumns(T,L){
  const m=T.length,W=zeros(m,L);let c=Array.from({length:m},(_,i)=>[i===0?o:z]);
  for(let j=0;j<L;j++){for(let i=0;i<m;i++)W[i][j]=c[i][0];c=mm(T,c)}
  return W;
 }
 function stein(T){
  const m=T.length,n=m*m,A=zeros(n,n),b=zeros(n,1);b[0][0]=o;
  for(let i=0;i<m;i++)for(let j=0;j<m;j++)for(let k=0;k<m;k++)for(let l=0;l<m;l++){
   const d=(i===k&&j===l)?o:z;A[i*m+j][k*m+l]=sub(d,mul(T[i][k],T[j][l]));
  }
  const x=solve(A,b);return Array.from({length:m},(_,i)=>Array.from({length:m},(_,j)=>x[i*m+j][0]));
 }
 function assert(b,s){if(!b)throw Error(s)}
 const count={fixtures:0,finiteDeterminant:0,stein:0,infiniteDeterminant:0,psdMinors:0,traceProduct:0,projectionBound:0,zeroRootBound:0,periodic:0,monicNoRoot:0};
 function fixture(a,roots,J){
  const m=roots.length,L=J+m;
  let p=[o];for(const b of roots)p=conv(p,[neg(b),o]);
  const T=companion(p),W=quotientColumns(T,L),G=gram(a,L),K=mm(mm(W,inv(G)),trans(W));
  const detK=det(K),DJ=det(gram(conv(p,a),J));
  assert(eq(DJ,mul(det(G),detK)),"finite determinant");count.finiteDeterminant++;
  const X=stein(T),e=zeros(m,m);e[0][0]=o;
  const lhs=ms(X,ma(mm(mm(T,X),trans(T)),e));
  assert(lhs.every(row=>row.every(isz)),"Stein equation");count.stein++;
  const MV=inv(matrixEval(a,T)),I=mm(mm(MV,X),trans(MV));let closed=o;
  for(const b of roots)closed=div(closed,pow(evalp(a,b),2));
  for(const b of roots)for(const c of roots)closed=div(closed,sub(o,mul(b,c)));
  assert(eq(det(I),closed),"infinite determinant");count.infiniteDeterminant++;
  const diff=ms(I,K);
  for(let mask=1;mask<(1<<m);mask++){
   const inds=Array.from({length:m},(_,i)=>i).filter(i=>mask&(1<<i));
   assert(le(z,det(inds.map(i=>inds.map(j=>diff[i][j])))),"positive loss");count.psdMinors++;
  }
  const eta=sub(q(m),trace(mm(inv(I),K)));
  assert(le(z,eta)&&le(sub(o,eta),div(detK,det(I)))&&le(div(detK,det(I)),o),"trace-product");count.traceProduct++;
  const invE=div(det(gram(a,J)),det(gram(a,J+1)));
  const bmax=roots.reduce((s,b)=>max(s,q(abs(b[0]),b[1])),z);
  const ss=q(m*(m+1)*(2*m+1)/6);
  const upper=add(mul(q(2*m),sub(o,invE)),mul(q(32),mul(pow(bmax,2),ss)));
  assert(le(eta,upper),"uniform squared projection bound");count.projectionBound++;
  if(roots.every(isz)){
   assert(le(eta,mul(q(m),sub(o,invE))),"zero root sharper bound");count.zeroRootBound++;
  }
  count.fixtures++;
  return {ratio:div(detK,det(I))};
 }
 for(let seed=0;seed<54;seed++){
  const m=1+seed%3,J=(seed*5)%6;
  const roots=Array.from({length:m},(_,i)=>q((seed%6===0)?0:((seed+i*(seed%4))%7)-3,10));
  const a=[o,...Array.from({length:1+seed%5},(_,i)=>q(((seed*3+i*7)%7)-3,32))];
  fixture(a,roots,J);
 }
 for(let p=2;p<=9;p++){
  const a=Array(2*p+1).fill(z);a[0]=o;a[p]=q(1,4);a[2*p]=q(-1,16);
  for(let J=0;J<p;J++){
   const b=q(1,7),{ratio}=fixture(a,[b],J);
   const actual=div(mul(pow(evalp(a,b),2),sub(o,pow(b,2*(J+1)))),gram(a,1)[0][0]);
   assert(eq(ratio,actual),"periodic one-root projection");count.periodic++;
  }
 }
 return count;
}
console.log(JSON.stringify(replay()));
