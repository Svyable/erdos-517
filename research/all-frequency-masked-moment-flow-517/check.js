'use strict';
function replay(){
 const abs=x=>x<0n?-x:x;
 function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a}
 function q(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let d=gcd(a,b);return [a/d,b/d]}
 const z=q(0),o=q(1),add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>q(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a),sq=a=>mul(a,a);
 const pow=(a,n)=>q(a[0]**BigInt(n),a[1]**BigInt(n)),min=(a,b)=>le(a,b)?a:b;
 const sum=a=>a.reduce(add,z);
 const t=A=>A[0].map((_,i)=>A.map(row=>row[i]));
 const mm=(A,B)=>A.map(row=>B[0].map((_,j)=>sum(row.map((a,k)=>mul(a,B[k][j])))));
 const eye=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?o:z));
 function inv(A){const n=A.length,C=A.map((row,i)=>row.concat(eye(n)[i]));for(let i=0;i<n;i++){let j=i;while(j<n&&C[j][i][0]===0n)j++;if(j===n)throw Error("singular");[C[i],C[j]]=[C[j],C[i]];let p=C[i][i];for(let k=0;k<2*n;k++)C[i][k]=div(C[i][k],p);for(let j=0;j<n;j++)if(j!==i){let a=C[j][i];for(let k=0;k<2*n;k++)C[j][k]=sub(C[j][k],mul(a,C[i][k]));}}return C.map(row=>row.slice(n))}
 const gram=A=>mm(t(A),A);
 const pr=A=>mm(mm(A,inv(gram(A))),t(A));
 const assert=(b,msg)=>{if(!b)throw Error(msg)};
 function sqrtSumBound(v,a,b){if(le(v,add(a,b)))return true;return le(sq(sub(v,add(a,b))),mul(q(4),mul(a,b)))}
 const count={fixtures:0,projection:0,leverage:0,cumulative:0,crossIdentity:0,crossBounds:0,tailBounds:0,wholeMaskBounds:0,geometricCorrelations:0,geometricMomentLowerBounds:0};
 for(let seed=0;seed<36;seed++){
  const J=1+seed%3,n0=2+seed%4,g=1+seed%5,N=n0+J-1,n1=N+g,degree=n1+2+seed%3,rows=degree+J;
  let a=Array(degree+1).fill(z);a[0]=o;a[n0]=q((seed%5)+1,3);a[n1]=q(-1,2);a[degree]=q(seed%7+1,7);
  if(n0>2)a[1]=q(seed%3-1,5);
  const C=Array.from({length:rows},(_,i)=>Array.from({length:J},(_,j)=>a[i-j]||z));
  const x=[q(1,2),q(2,3),q(3,4)][seed%3],x2=sq(x);
  const Cr=C.map((row,i)=>row.map(v=>mul(v,pow(x,i))));
  const B=gram(C.slice(0,N+1)),BI=inv(B),Pi=pr(Cr),P2=mm(Pi,Pi);
  for(let i=0;i<rows;i++)for(let j=0;j<rows;j++){assert(eq(Pi[i][j],P2[i][j]),"idempotence");count.projection++}
  const p=Pi.map((row,i)=>row[i]);assert(eq(sum(p),q(J)),"trace");
  const eta=sum(p.slice(N+1)),qi=C.slice(N+1).map(row=>mm(mm([row],BI),t([row]))[0][0]),LR=sum(qi),delta=mul(LR,pow(x2,g));
  for(let i=N+1;i<rows;i++){assert(le(p[i],mul(qi[i-N-1],pow(x2,i-N))),"leverage");count.leverage++}
  assert(le(eta,delta),"eta");
  let cross=z,tt=z;
  for(let i=N+1;i<rows;i++)for(let j=0;j<rows;j++)if(j<=N)cross=add(cross,sq(Pi[i][j]));else tt=add(tt,sq(Pi[i][j]));
  assert(eq(cross,sub(eta,tt)),"cross trace identity");count.crossIdentity++;
  const U=C.map(row=>row.some(v=>v[0]!==0n)),s=U.slice(0,N+1).filter(Boolean).length;
  const Cn=Array(rows).fill(z),Tn=Array(rows).fill(z),Mn=Array(rows).fill(z),mask=Array(rows).fill(true);
  for(let n=1;n<rows;n++){
   assert(le(sum(p.slice(N+g+n)),mul(delta,pow(x2,n))),"cumulative leverage");count.cumulative++;
   for(let i=0;i+n<rows;i++){
    let v=Pi[i][i+n];Mn[n]=add(Mn[n],v);
    if(i>N)Tn[n]=add(Tn[n],v);
    else if(i+n>N)Cn[n]=add(Cn[n],v);
    else if(U[i]&&U[i+n])mask[n]=false;
   }
   assert(le(sq(Tn[n]),mul(mul(eta,delta),pow(x2,n))),"tail point");count.tailBounds++;
   if(mask[n])assert(eq(Mn[n],add(Cn[n],Tn[n])),"mask identity");
  }
  for(let L=0;L<rows;L++){
   let cr=z,ta=z,mo=z;
   for(let n=L+1;n<rows;n++){cr=add(cr,div(sq(Cn[n]),q(n)));ta=add(ta,div(sq(Tn[n]),q(n)));if(mask[n])mo=add(mo,div(sq(Mn[n]),q(n)));}
   let cb=mul(min(o,q(s,L+1)),cross),tb=div(mul(mul(eta,delta),pow(x2,L+1)),mul(q(L+1),sub(o,x2)));
   assert(le(cr,cb),"harmonic cross cut");count.crossBounds++;
   assert(le(ta,tb),"summed tail");count.tailBounds++;
   assert(sqrtSumBound(mo,cb,tb),"whole mask");count.wholeMaskBounds++;
  }
  count.fixtures++;
 }
 for(let seed=1;seed<=24;seed++){
  const b=q(seed+1,seed+2),c=q(1,2*(seed+2)),p=2+seed%5,t0=div(sq(c),sub(o,sq(b))),E=add(o,t0);
  for(let k=1;k<=8;k++){
   let M=div(add(mul(c,pow(b,k-1)),mul(t0,pow(b,k))),E);
   const K=20;
   const finite=add(mul(c,pow(b,k-1)),mul(mul(t0,pow(b,k)),sub(o,pow(sq(b),K))));
   const rest=mul(mul(t0,pow(b,k)),pow(sq(b),K));
   assert(eq(M,div(add(finite,rest),E)),"correlation");count.geometricCorrelations++;
   assert(le(div(sq(div(mul(t0,pow(b,k)),E)),q(k*p)),div(sq(M),q(k*p))),"moment lower");count.geometricMomentLowerBounds++;
  }
 }
 return count;
}
console.log(JSON.stringify(replay()));
