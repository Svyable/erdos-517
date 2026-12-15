'use strict';
function replay(){
 const Z=0n,O=1n;
 function assert(b,s){if(!b)throw Error(s)}
 function det(A){const n=A.length;if(n===0)return O;if(n===1)return A[0][0];let v=Z;for(let j=0;j<n;j++)v+=(j%2?-O:O)*A[0][j]*det(A.slice(1).map(row=>row.filter((_,k)=>k!==j)));return v}
 const tr=A=>A.reduce((s,row,i)=>s+row[i],Z);
 const trans=A=>Array.from({length:A[0].length},(_,j)=>A.map(r=>r[j]));
 const mm=(A,B)=>A.map(row=>Array.from({length:B[0].length},(_,j)=>row.reduce((s,x,k)=>s+x*B[k][j],Z)));
 const add=(A,B)=>A.map((r,i)=>r.map((x,j)=>x+B[i][j]));
 const sub=(A,B)=>A.map((r,i)=>r.map((x,j)=>x-B[i][j]));
 const scale=(A,x)=>A.map(r=>r.map(v=>v*x));
 const adj=A=>A.map((_,i)=>A.map((_,j)=>(i+j)%2===0?det(A.filter((_,k)=>k!==j).map(r=>r.filter((_,k)=>k!==i))):-det(A.filter((_,k)=>k!==j).map(r=>r.filter((_,k)=>k!==i)))));
 const gram=(C,J,lo,hi,weight=()=>O)=>Array.from({length:J},(_,j)=>Array.from({length:J},(_,k)=>{let s=Z;for(let i=lo;i<hi;i++)s+=weight(i)*C[i][j]*C[i][k];return s}));
 const eq=(A,B)=>A.every((row,i)=>row.every((x,j)=>x===B[i][j]));
 function psd(A){for(let mask=1;mask<(1<<A.length);mask++){const I=A.map((_,i)=>i).filter(i=>(mask>>i)&1);assert(det(I.map(i=>I.map(j=>A[i][j])))>=Z,"PSD minor");counts.psdMinors++}}
 function conv(a,b){const c=Array(a.length+b.length-1).fill(Z);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c}
 function columns(a,J,r){return Array.from({length:a.length+J-1},(_,i)=>Array.from({length:J},(_,j)=>(a[i-j]??Z)*r**BigInt(i)))}
 function choose(n,k,cb){function f(start,I){if(I.length===k){cb(I);return}for(let i=start;i<=n-(k-I.length);i++)f(i+1,I.concat(i))}f(0,[])}
 const counts={fixtures:0,psdMinors:0,oddsDeterminant:0,retainedMinor:0,outerLoss:0,projection:0,flux:0,gapVariance:0,rowSubsets:0,countMoments:0,countPolynomial:0,synchronized:0};
 function fixture(a,J,n,np){
  const N=n+J-1,g=np-N,L=a.length+J-1,C=columns(a,J,O),C2=columns(a,J,2n);
  assert(g>=1,"valid gap");
  const B=gram(C,J,0,N+1),E=gram(C,J,N+1,L),G=add(B,E),B2=gram(C2,J,0,N+1),E2=gram(C2,J,N+1,L),G2=add(B2,E2);
  const db=det(B),de=det(E),d=det(G),db2=det(B2),d2=det(G2);
  assert(db>Z&&de>Z&&db2>Z,"prefix/tail rank");
  const I=Array.from({length:J},(_,i)=>n+i);
  assert(det(I.map(i=>C[i]))===a[n]**BigInt(J),"triangular last-supported minor");counts.retainedMinor++;
  const ub=2n**BigInt(2*N),lb=2n**BigInt(2*np),c=2n**BigInt(2*g);
  psd(sub(scale(B,ub),B2));psd(sub(E2,scale(E,lb)));
  assert(d2*db>=det(add(B,scale(E,c)))*db2,"odds determinant comparison");counts.oddsDeterminant++;
  assert(c*(d-db)*db2<=(d2-db2)*db,"outer determinant-loss amplification");counts.outerLoss++;
  const A=adj(G),P=mm(mm(C,A),trans(C));
  assert(eq(mm(P,P),scale(P,d))&&tr(P)===BigInt(J)*d,"projection identity");counts.projection++;
  const etaNum=tr(mm(A,E)),VNum=etaNum*d-tr(mm(mm(A,E),mm(A,E)));
  let cross=Z,flux=Z;
  for(let i=N+1;i<L;i++)for(let j=0;j<=N;j++){const q=P[i][j]**2n;cross+=q;flux+=2n*BigInt(i-j)*q;}
  assert(cross===VNum,"projection variance");
  const Ep=gram(C,J,N+1,L,i=>2n*BigInt(i)),Gp=gram(C,J,0,L,i=>2n*BigInt(i));
  const analyticDerivativeNum=tr(mm(A,Ep))*d-tr(mm(mm(mm(A,Gp),A),E));
  assert(flux===analyticDerivativeNum,"derivative/flux");counts.flux++;
  assert(flux>=2n*BigInt(g)*VNum,"gap variance");counts.gapVariance++;
  const coeff=Array(J+1).fill(Z);
  choose(L,J,I=>{const k=I.filter(i=>i>N).length;coeff[k]+=det(I.map(i=>C[i]))**2n;counts.rowSubsets++});
  const total=coeff.reduce((s,x)=>s+x,Z),moment=coeff.reduce((s,x,i)=>s+BigInt(i)*x,Z),moment2=coeff.reduce((s,x,i)=>s+BigInt(i*i)*x,Z);
  assert(total===d&&moment===etaNum&&moment2*d-moment**2n===VNum,"exact count moments");counts.countMoments++;
  for(let y=0;y<=J+1;y++){assert(coeff.reduce((s,x,i)=>s+x*BigInt(y)**BigInt(i),Z)===det(add(B,scale(E,BigInt(y)))),"count polynomial");counts.countPolynomial++}
  counts.fixtures++;
 }
 for(let seed=0;seed<48;seed++){
  const J=1+seed%3,n=1+seed%4,g=1+(seed*7)%5,np=n+J-1+g;
  const a=Array(np+3).fill(Z);a[0]=O;
  for(let i=1;i<=n;i++)a[i]=BigInt((seed+i*3)%5-2);
  a[n]=BigInt(1+seed%3);a[np]=BigInt(1+seed%5);a[np+2]=BigInt(-1-seed%2);
  fixture(a,J,n,np);
 }
 for(let J=1;J<=4;J++)for(let n=1;n<=3;n++)for(let extra=1;extra<=3;extra++){
  const p=n+J+extra,T=Array.from({length:n+1},(_,i)=>BigInt(i%2===0?i+1:-i)),U=Array(2*p+1).fill(Z);U[0]=O;U[p]=2n;U[2*p]=-3n;
  const C=columns(conv(T,U),J,O),N=n+J-1,B=gram(C,J,0,N+1),E=gram(C,J,N+1,C.length);
  assert(eq(E,scale(B,13n)),"exact synchronous blocks");
  assert(det(add(B,E))===14n**BigInt(J)*det(B),"block determinant");counts.synchronized++;
 }
 return counts;
}
console.log(JSON.stringify(replay()));
