'use strict';
function replay(){
 const abs=x=>x<0n?-x:x;
 function gcd(a,b){a=abs(a);b=abs(b);while(b!==0n)[a,b]=[b,a%b];return a}
 function q(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g]}
 const z=q(0),o=q(1),add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>q(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a),iszero=a=>a[0]===0n,pow=(a,n)=>n>=0?q(a[0]**BigInt(n),a[1]**BigInt(n)):q(a[1]**BigInt(-n),a[0]**BigInt(-n));
 const eye=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?o:z));
 const trans=A=>Array.from({length:A[0].length},(_,j)=>A.map(row=>row[j]));
 const mm=(A,B)=>A.map(row=>Array.from({length:B[0].length},(_,j)=>row.reduce((v,a,k)=>add(v,mul(a,B[k][j])),z)));
 const ma=(A,B)=>A.map((row,i)=>row.map((x,j)=>add(x,B[i][j])));
 const ms=(A,B)=>A.map((row,i)=>row.map((x,j)=>sub(x,B[i][j])));
 const trace=A=>A.reduce((v,row,i)=>add(v,row[i]),z);
 const ix=(A,I)=>I.map(i=>I.map(j=>A[i][j]));
 const subsets=n=>Array.from({length:1<<n},(_,m)=>Array.from({length:n},(_,i)=>i).filter(i=>(m>>i)&1));
 function det(A){
  const n=A.length,B=A.map(row=>row.slice());let d=o;
  for(let i=0;i<n;i++){
   let j=i;while(j<n&&iszero(B[j][i]))j++;if(j===n)return z;
   if(j!==i){[B[i],B[j]]=[B[j],B[i]];d=neg(d)}
   const p=B[i][i];d=mul(d,p);
   for(let k=i+1;k<n;k++){const t=div(B[k][i],p);for(let l=i+1;l<n;l++)B[k][l]=sub(B[k][l],mul(t,B[i][l]));B[k][i]=z}
  }return d
 }
 function inv(A){
  const n=A.length,I=eye(n),C=A.map((row,i)=>row.concat(I[i]));
  for(let i=0;i<n;i++){
   let j=i;while(j<n&&iszero(C[j][i]))j++;if(j===n)throw Error("singular");
   [C[i],C[j]]=[C[j],C[i]];const p=C[i][i];for(let k=i;k<2*n;k++)C[i][k]=div(C[i][k],p);
   for(let j=0;j<n;j++)if(j!==i){const t=C[j][i];for(let k=i;k<2*n;k++)C[j][k]=sub(C[j][k],mul(t,C[i][k]))}
  }return C.map(row=>row.slice(n))
 }
 function assert(b,s){if(!b)throw Error(s)}
 const counts={fixtures:0,homogeneity:0,schur:0,radialPSD:0,cutoffPSD:0,minorTransport:0,weightedDeterminant:0,scalarContraction:0,traceContraction:0,derivative:0,eventDerivative:0,periodicTail:0};
 function psd(A,key){for(const I of subsets(A.length)){if(I.length){assert(le(z,det(ix(A,I))),key);counts[key]++}}}
 function reciprocal(a){let v=[o];for(let n=1;n<a.length;n++){let s=z;for(let j=1;j<=n;j++)s=add(s,mul(a[j],v[n-j]));v.push(neg(s))}return v}
 function graph(a,N,M){
  const v=reciprocal(a);
  return Array.from({length:N},(_,k)=>Array.from({length:M},(_,j)=>{let s=j+1,x=z,y=z;for(let i=0;i<s;i++)x=add(x,mul(a[k+s-i],v[i]));for(let i=s;i<=k+s;i++)y=add(y,mul(a[k+s-i],v[i]));assert(eq(x,neg(y)),"reciprocal graph");return x}))
 }
 function gram(R){return ma(eye(R[0].length),mm(trans(R),R))}
 function D(R,k){if(!k)return o;const A=R.map(row=>row.slice(0,k));return det(gram(A))}
 function S(R,k){
  const B=R.map(row=>row.slice(k));let H=eye(R.length);
  if(k){const A=R.map(row=>row.slice(0,k));H=ma(H,mm(A,trans(A)))}
  return mm(mm(trans(B),inv(H)),B)
 }
 function logDerivative(R,k){
  if(!k)return z;
  const A=R.map(row=>row.slice(0,k)),B=A.map((row,i)=>row.map((v,j)=>mul(v,q(i+j+1))));
  const G=gram(A),Gp=ma(mm(trans(A),B),mm(trans(B),A));
  return trace(mm(inv(G),Gp))
 }
 for(let seed=1;seed<=32;seed++){
  const N=2+seed%3,M=2+seed%4,Njet=N+M-1;
  const a=[o,...Array.from({length:Njet},(_,i)=>q((seed*17+i*7+i*i*seed)%9-4,1+(i+seed)%3))];
  if(seed%3===0)for(let i=1;i<a.length;i++)if(i%2)a[i]=z;
  const scale=seed%2?q(3,2):q(2),A=graph(a,N,M),B=graph(a.map((x,n)=>mul(x,pow(scale,n))),N,M);
  for(let k=0;k<N;k++)for(let s=0;s<M;s++){assert(eq(B[k][s],mul(A[k][s],pow(scale,k+s+1))),"homogeneous graph");counts.homogeneity++}
  const dA=D(A,M),dB=D(B,M);
  for(let q0=0;q0<M;q0++){
   const Sa=S(A,q0),Sb=S(B,q0),detSa=det(ma(eye(M-q0),Sa)),detSb=det(ma(eye(M-q0),Sb));
   assert(eq(detSa,div(dA,D(A,q0)))&&eq(detSb,div(dB,D(B,q0))),"Schur determinant");counts.schur+=2;
   const scaled=Sb.map((row,i)=>row.map((x,j)=>mul(x,pow(scale,-i-j-2))));
   psd(ms(scaled,Sa),"radialPSD");
   const W=mm(Sa,inv(ma(eye(M-q0),Sa)));
   const weighted=W.reduce((s,row,i)=>add(s,mul(q(i+1),row[i])),z);
   const deriv=sub(logDerivative(A,M),logDerivative(A,q0));
   assert(le(mul(q(2),weighted),deriv),"weighted derivative");counts.derivative++;
   assert(le(mul(q(2),sub(o,div(o,detSa))),deriv),"event derivative");counts.eventDerivative++;
   for(let J=q0;J<M;J++){
    const Sj=S(A,J),I=Array.from({length:M-J},(_,i)=>i+J-q0),comp=ix(Sa,I),compB=ix(Sb,I),scaledB=ix(scaled,I);
    psd(ms(comp,Sj),"cutoffPSD");
    let wsum=z;
    for(const K of subsets(M-J)){
     if(!K.length)continue;
     const w=K.reduce((sum,i)=>sum+i+J-q0+1,0),bound=mul(pow(scale,-2*w),det(ix(compB,K)));
     assert(le(det(ix(Sj,K)),bound),"principal minor radial");counts.minorTransport++;
     wsum=add(wsum,bound)
    }
    const ej=sub(det(ma(eye(M-J),Sj)),o),c=pow(scale,-2*(J-q0+1));
    assert(le(ej,wsum)&&eq(wsum,sub(det(ma(eye(M-J),scaledB)),o)),"weighted sum");counts.weightedDeterminant++;
    assert(le(ej,mul(c,sub(detSb,o))),"scalar contraction");counts.scalarContraction++;
    assert(le(trace(Sj),mul(c,trace(compB)))&&le(trace(compB),trace(Sb)),"trace contraction");counts.traceContraction++;
   }
  }
  counts.fixtures++;
 }
 // Exact finite tail lower-bound model at a=(k+1)/2: geometric ratios <=1/4.
 for(let k=0;k<60;k++){
  const a=q(k+1,2);let term=o,sum=z;
  for(let l=k+1;l<=k+50;l++){const ratio=pow(div(a,q(l)),2);assert(le(ratio,q(1,4)),"periodic ratio");counts.periodicTail++;term=mul(term,ratio);sum=add(sum,term)}
  assert(le(sum,q(1,3)),"periodic partial sum");counts.periodicTail++
 }
 return counts
}
console.log(JSON.stringify(replay()));
