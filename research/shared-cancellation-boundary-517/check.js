'use strict';
const assert = (c,m) => {if(!c)throw Error(m)};
const abs=x=>x<0n?-x:x;
const sum=a=>a.reduce((x,y)=>x+y,0n);
const l1=a=>sum(a.map(abs));
const sq=a=>sum(a.map(x=>x*x));
const at=(a,n)=>n>=0&&n<a.length?a[n]:0n;
const conv=(a,b,n)=>sum(a.map((x,i)=>x*at(b,n-i)));
const range=(a,b)=>Array.from({length:Math.max(0,b-a+1)},(_,i)=>a+i);
let seed=17n;
function rand(n){seed=(48271n*seed)%2147483647n;return Number(seed%BigInt(n));}
let counts={fixtures:0,interior:0,certificates:0,locked:0,wall:0};
for(let j=0;j<800;j++){
 const N=3+rand(26),d=rand(N+1);
 const u=range(0,2*N+1).map(()=>rand(4)?0n:BigInt(rand(9)-4));
 u[0]=BigInt(1+rand(20));
 const h=range(0,2*N).map(()=>BigInt(rand(13)-6));
 const b=h.map((x,i)=>i>=N?x:0n),p=u.slice(0,d+1);
 const L=l1(p),e=l1(u.slice(d+1)),J2=sq(h);
 const m=u[0]>l1(p.slice(1))?u[0]-l1(p.slice(1)):0n;
 const max=b.reduce((x,y)=>abs(y)>x?abs(y):x,0n);
 let K=0;
 for(const n of range(N+d,2*N)){
  const c=conv(p,b,n),v=conv(u,h,n);
  assert(c===conv(p,h,n),'interior equality');
  if(v!==0n)K++;
  else assert(c===-conv(u.map((x,i)=>i>d?x:0n),h,n),'tail identity');
  counts.interior++;
 }
 const c2=sq(range(N,2*N+d).map(n=>conv(p,b,n)));
 const rhs=e*e*J2+BigInt(K+2*d)*L*L*max*max;
 assert(m*m*sq(b)<=c2&&c2<=rhs,'spectral budget');
 counts.certificates++;counts.fixtures++;
}
for(let j=0;j<180;j++){
 const d=1+rand(8),N=d+1+rand(40),end=2*N+d;
 const u=[1n,...range(1,d).map(()=>BigInt(rand(5)-2))];
 if(u[d]===0n)u[d]=1n;
 const h=[0n];
 // Exact formal Euler logarithmic derivative: U H = D_E U.
 for(const n of range(1,end))h.push(BigInt(n)*at(u,n)-sum(range(1,Math.min(d,n)).map(i=>u[i]*h[n-i])));
 const b=h.map((x,i)=>i>=N&&i<=2*N?x:0n);
 const rem=h.map((x,i)=>x-b[i]);
 let max=0n;
 for(const q of range(N,2*N))if(abs(h[q])>max)max=abs(h[q]);
 for(const n of range(N,end)){
  const c=conv(u,b,n);
  assert(conv(u,rem,n)===-c,'exact common cancellation');
  if(n>=N+d&&n<=2*N)assert(c===0n,'zero interior');
  counts.locked++;
 }
 const energy=sq(range(N,end).map(n=>conv(u,rem,n)));
 assert(energy<=2n*BigInt(d)*l1(u)**2n*max**2n,'boundary budget');
}
for(const N of [2,3,10,100,1000,10000]){
 const u=[1n,1n],h=range(0,2*N+1).map(i=>i===0?0n:i%2?1n:-1n);
 const b=h.map((x,i)=>i>=N&&i<=2*N?x:0n);
 const rem=h.map((x,i)=>x-b[i]);
 assert(sq(b)===BigInt(N+1),'singleton demands');
 assert(sq(range(N,2*N+1).map(n=>conv(u,rem,n)))===2n,'sharp wall');
 counts.wall++;
}
console.log(JSON.stringify(counts));
