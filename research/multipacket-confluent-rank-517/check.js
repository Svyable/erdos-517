'use strict';
function replay(){
const assert=(x,m)=>{if(!x)throw Error(m)};
const abs=x=>x<0n?-x:x;
const fact=n=>{let a=1n;for(let j=2;j<=n;j++)a*=BigInt(j);return a};
function det(A){
 const n=A.length;if(!n)return 1n;A=A.map(r=>r.slice());let sign=1n,prev=1n;
 for(let k=0;k<n-1;k++){
  let i=k;while(i<n&&A[i][k]===0n)i++;if(i===n)return 0n;
  if(i!==k){[A[i],A[k]]=[A[k],A[i]];sign=-sign}
  const p=A[k][k];for(let i=k+1;i<n;i++){for(let j=k+1;j<n;j++){const v=A[i][j]*p-A[i][k]*A[k][j];assert(v%prev===0n,"Bareiss exactness");A[i][j]=v/prev}A[i][k]=0n}prev=p;
 }return sign*A[n-1][n-1];
}
let seed=83517;const rand=n=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed%n};
let determinants=0,confluent=0,zeroExponent=0,phaseWalls=0,fourierRanks=0,weightedBudgets=0,moduli=0,energyBounds=0;
for(let trial=0;trial<450;trial++){
 const b=1+rand(4),t=[],l=[];let ti=0;
 for(let i=0;i<b;i++){ti+=1+rand(4);t.push(ti);l.push(1+rand(3))}
 const r=l.reduce((a,b)=>a+b,0),ks=[];let k=rand(3);for(let j=0;j<r;j++){ks.push(k);k+=1+rand(3)}
 const A=[];for(let i=0;i<b;i++)for(let h=0;h<l[i];h++)A.push(ks.map(k=>BigInt(k)**BigInt(h)*BigInt(t[i])**BigInt(k)));
 const D=det(A);let num=1n,den=1n;
 for(let j=0;j<r;j++){den*=fact(j);for(let i=0;i<j;i++)num*=BigInt(ks[j]-ks[i])}
 for(let i=0;i<b;i++){for(let h=0;h<l[i];h++)num*=fact(h);for(let j=i+1;j<b;j++){let e=BigInt(l[i]*l[j]);num*=BigInt(t[j]-t[i])**e;den*=BigInt(t[j])**e}}
 assert(D>0n&&D*den>=num,"confluent determinant bound");determinants++;if(l.some(x=>x>1))confluent++;if(ks[0]===0)zeroExponent++;
}
for(let k=0;k<80;k++){
 const A=[1n,2n,-3n].map(t=>[t**BigInt(k),t**BigInt(k+1),t**BigInt(k+3)]);
 assert(det(A)===0n&&A.every(r=>r[2]-7n*r[1]+6n*r[0]===0n),"cubic wall");
 assert(A[0][0]*A[1][1]-A[0][1]*A[1][0]!==0n,"rank two");phaseWalls++;
}
const P=97,mod=x=>((x%P)+P)%P;
function pow(x,n){let a=1;x=mod(x);while(n){if(n%2)a=mod(a*x);x=mod(x*x);n=Math.floor(n/2)}return a}
function rank(A){if(!A.length)return 0;A=A.map(r=>r.map(mod));let s=0;for(let j=0;j<A[0].length&&s<A.length;j++){let i=s;while(i<A.length&&!A[i][j])i++;if(i===A.length)continue;[A[i],A[s]]=[A[s],A[i]];let v=pow(A[s][j],P-2);A[s]=A[s].map(x=>mod(x*v));for(let t=s+1;t<A.length;t++){let c=A[t][j];A[t]=A[t].map((x,k)=>mod(x-c*A[s][k]))}s++}return s}
let primitive=2;while(pow(primitive,48)===1||pow(primitive,32)===1)primitive++;
for(let trial=0;trial<120;trial++){
 const q=[1,2,3,4,6,8,12][rand(7)],zeta=pow(primitive,96/q),packets=[],seen=new Set();const b=1+rand(3);
 while(packets.length<b){const alpha=1+rand(96),s=pow(alpha,q);if(!seen.has(s)){seen.add(s);packets.push({alpha,s,m:1+rand(3)})}}
 const J=[...new Set(Array.from({length:2+rand(20)},()=>rand(80)))].sort((a,b)=>a-b),A=[];
 for(const {alpha,m} of packets)for(let l=0;l<q;l++)for(let h=0;h<m;h++)A.push(J.map(n=>mod(pow(n,h)*pow(mod(alpha*pow(zeta,l)),n))));
 let laneRank=0;for(let a=0;a<q;a++){const K=J.filter(j=>j%q===a).map(j=>(j-a)/q),L=[];for(const {s,m} of packets)for(let h=0;h<m;h++)L.push(K.map(k=>mod(pow(k,h)*pow(s,k))));laneRank+=rank(L)}
 assert(rank(A)===laneRank,"Fourier confluent rank decomposition");fourierRanks++;
}
for(let trial=0;trial<500;trial++){
 const N=1+rand(40),M=rand(5*N+1),C=Math.floor(M/N),J=[...new Set(Array.from({length:rand(30)},()=>rand(M+1)))].sort((a,b)=>a-b),K=J.length;
 const coeff=J.map(()=>BigInt(rand(19)-9)),w=coeff.map(c=>c*c),W=w.reduce((a,b)=>a+b,0n),freq=J.map(()=>0);let sumBad=0n;
 for(let q=N;q<=2*N;q++){
  const lanes=new Map();for(let i=0;i<K;i++){let a=J[i]%q;if(!lanes.has(a))lanes.set(a,[]);lanes.get(a).push(i)}
  let bad=0n;for(const ids of lanes.values())if(ids.length>1){assert(ids.length<=C+1,"lane size");for(const i of ids){freq[i]++;bad+=w[i]}}
  sumBad+=bad;moduli++;
  for(const sign of [0,1]){let Q=0n;for(const ids of lanes.values()){let a=ids.reduce((s,i)=>s+coeff[i]*(sign&&J[i]%2?-1n:1n),0n);Q+=a*a}assert(Q-W>=-bad&&Q-W<=BigInt(C)*bad,"energy bound");energyBounds++}
  assert(lanes.size>=K-[...lanes.values()].filter(x=>x.length>1).reduce((s,x)=>s+x.length,0),"rank deletion");
 }
 const cap=C*Math.max(0,K-1);assert(freq.every(x=>x<=cap)&&sumBad<=BigInt(cap)*W,"weighted collision budget");weightedBudgets++;
}
return {determinants,confluent,zeroExponent,phaseWalls,fourierRanks,weightedBudgets,moduli,energyBounds}
}
console.log(JSON.stringify(replay()));

function perturbationReplay(){
 const assert=(b,m)=>{if(!b)throw Error(m)};
 const mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
 const add=(a,b)=>[a[0]+b[0],a[1]+b[1]];
 const scale=(a,c)=>[a[0]*c,a[1]*c];
 const norm2=a=>a[0]*a[0]+a[1]*a[1];
 const pow=(a,n)=>{let r=[1n,0n];for(let i=0;i<n;i++)r=mul(r,a);return r};
 let seed=51780;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 let perturbations=0,zeroPerturbations=0,singletonWalls=0,exactPackets=0;
 for(let trial=0;trial<500;trial++){
   const q=[1,2,4][rand(3)],d=1+rand(20),D=20n,t=BigInt(rand(8));
   const zeta=q===1?[1n,0n]:q===2?[-1n,0n]:[0n,1n];
   const J=[0,...Array.from({length:d},(_,i)=>i+1).filter(()=>rand(3)===0)];
   const a=J.map(()=>BigInt(1+rand(9))*(rand(2)?1n:-1n));
   const W=a.reduce((s,c)=>s+c*c,0n),Dd=D**BigInt(d);
   let diff2=0n,allZero=true;
   for(let l=0;l<q;l++){
     const z=pow(zeta,l);
     const u=BigInt(rand(Number(2n*t+1n)))-t;
     const v=BigInt(rand(Number(t-(u<0n?-u:u)+1n)))*(rand(2)?1n:-1n);
     assert(u*u+v*v<=t*t,"perturbation radius");
     const znew=mul(z,[D+u,v]);
     let old=[0n,0n],neu=[0n,0n];
     for(let j=0;j<J.length;j++){
       const n=J[j];
       old=add(old,scale(pow(z,n),a[j]*Dd));
       neu=add(neu,scale(pow(znew,n),a[j]*D**BigInt(d-n)));
     }
     diff2+=norm2(add(neu,scale(old,-1n)));
     if(norm2(old)!==0n)allZero=false;
   }
   const B=(D+t)**BigInt(d)-Dd;
   assert(diff2<=BigInt(q*(Math.floor(d/q)+1))*B*B*W,"discrete perturbation norm bound");
   perturbations++;if(t===0n)zeroPerturbations++;
   const lanes=new Map();for(const n of J)lanes.set(n%q,(lanes.get(n%q)||0)+1);
   if([...lanes.values()].includes(1)){assert(!allZero,"singleton lane cannot vanish on full grid");singletonWalls++}
 }
 for(const q of [1,2,4]){
   const zeta=q===1?[1n,0n]:q===2?[-1n,0n]:[0n,1n];
   for(let l=0;l<q;l++)assert(norm2(add([1n,0n],scale(pow(pow(zeta,l),q),-1n)))===0n,"binomial full packet");
   exactPackets++;
 }
 return {perturbations,zeroPerturbations,singletonWalls,exactPackets};
}
console.log(JSON.stringify(perturbationReplay()));
