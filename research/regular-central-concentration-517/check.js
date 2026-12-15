'use strict';
function replay(){
const abs=x=>x<0n?-x:x, gcd=(a,b)=>b===0n?abs(a):gcd(b,a%b);
const Q=(a,b=1n)=>{if(b===0n)throw Error("denominator");if(b<0n){a=-a;b=-b};const g=gcd(a,b);return [a/g,b/g]};
const add=(a,b)=>Q(a[0]*b[1]+a[1]*b[0],a[1]*b[1]), mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]), sub=(a,b)=>add(a,Q(-b[0],b[1])), div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]), le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a), sq=a=>mul(a,a), pow=(a,n)=>Q(a[0]**BigInt(n),a[1]**BigInt(n)), aq=a=>Q(abs(a[0]),a[1]);
const zero=Q(0n),one=Q(1n),two=Q(2n);
const z=(a,b=zero)=>[a,b],za=(a,b)=>z(add(a[0],b[0]),add(a[1],b[1])),zm=(a,b)=>z(sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0]))),zs=(a,q)=>z(mul(a[0],q),mul(a[1],q)),norm=a=>add(sq(a[0]),sq(a[1])),zeq=(a,b)=>eq(a[0],b[0])&&eq(a[1],b[1]);
const assert=(b,m)=>{if(!b)throw Error(m)};
const choose=(n,k)=>{let x=1n;for(let j=1;j<=k;j++)x=x*BigInt(n-j+1)/BigInt(j);return x};
let fejer=0,moments=0,calibration=0,abel=0,filters=0;
for(let N=1;N<=80;N++){
 const w=l=>Q(BigInt(N+1-l),BigInt(N+1));
 let S=zero;for(let l=1;l<=N;l++)S=add(S,sq(w(l)));
 assert(eq(S,Q(BigInt(N*(2*N+1)),BigInt(6*(N+1)))),"Fejer square sum");moments++;
 const angles=[z(Q(3n,5n),Q(4n,5n)),z(Q(5n,13n),Q(12n,13n)),z(Q(-1n)),z(one),z(zero,one)];
 for(const a of angles){
  let cur=z(one),s=z(one),f=one;
  for(let l=1;l<=N;l++){cur=zm(cur,a);s=za(s,cur);f=add(f,mul(two,mul(w(l),cur[0])))}
  assert(eq(f,div(norm(s),Q(BigInt(N+1))))&&le(zero,f),"Fejer positive");fejer++;
 }
 for(const scale of [Q(BigInt(N),BigInt(N+1)),one,Q(BigInt(N+1),BigInt(N))]){
  let last=mul(w(1),scale),variation=zero;
  for(let l=2;l<=N;l++){const next=mul(w(l),pow(scale,l));variation=add(variation,aq(sub(next,last)));last=next}
  variation=add(variation,last);assert(le(variation,Q(9n)),"Abel variation");abel++;
 }
}
for(let M=1;M<=48;M++){
 for(let l=1;l<=M;l++){
  assert(BigInt(l)*choose(M,l)===BigInt(M)*choose(M-1,l-1),"calibration derivative");calibration++;
 }
}
for(let i=1;i<=150;i++)for(const j of [1,2,4,10,31,100,1000]){
 const s=Q(BigInt(i),BigInt(j)),p=add(one,s);
 const b=div(mul(s,add(s,two)),mul(two,sq(p)));
 const r=div(mul(pow(s,4),add(mul(two,s),Q(3n))),mul(two,mul(pow(p,4),add(one,mul(two,s)))));
 assert(le(zero,b)&&le(b,Q(1n,2n))&&le(b,s),"filter bounds");
 assert(le(zero,r)&&le(r,one)&&le(r,mul(Q(3n,2n),mul(sq(s),sq(b)))),"residual bounds");
 assert(le(sub(one,div(b,s)),mul(Q(2n),s)),"linear limit");filters+=3;
}
return {fejer,moments,calibration,abel,filters,total:fejer+moments+calibration+abel+filters};
}
console.log(JSON.stringify(replay()));
