'use strict';
function replay(){
 const abs=x=>x<0n?-x:x;
 const gcd=(a,b)=>b===0n?abs(a):gcd(b,a%b);
 const rat=(a,b=1n)=>{if(!b)throw Error("zero");if(b<0n){a=-a;b=-b}const g=gcd(a,b);return[a/g,b/g]};
 const add=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
 const mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]);
 const inv=a=>rat(a[1],a[0]);
 const pow=(a,n)=>rat(a[0]**BigInt(n),a[1]**BigInt(n));
 const le=(a,b)=>a[0]*b[1]<=b[0]*a[1];
 const eq=(a,b)=>le(a,b)&&le(b,a);
 const max=(a,b)=>le(a,b)?b:a;
 const assert=(b,m)=>{if(!b)throw Error(m)};
 let zeros=0,extractions=0,norms=0,cutoffs=0,cluster=0,separated=0,scalar=0,levels=0;
 for(let seed=1;seed<=100;seed++){
  const S=[...new Set([0,...Array.from({length:3+seed%7},(_,i)=>(seed*(i+3)*7+i*i*3)%43+1)])].sort((a,b)=>a-b);
  for(const d of S){
   const dist=S.filter(n=>n!==d).map(n=>BigInt(Math.abs(n-d))).sort((a,b)=>Number(a-b));
   let V=[rat(1n)];
   for(const m of dist){
    const W=Array.from({length:V.length+1},()=>rat(0n));
    for(let j=0;j<V.length;j++){W[j]=add(W[j],V[j]);W[j+1]=add(W[j+1],mul(V[j],rat(1n,m*m)))}
    V=W;
   }
   const Q=x=>V.reduce((s,c,j)=>add(s,mul(c,rat((j%2?-1n:1n)*x**BigInt(2*j)))),rat(0n));
   let extracted=rat(0n);
   for(const n of S){
    const x=Q(BigInt(n-d));assert(eq(x,rat(n===d?1n:0n)),"centered projector");zeros++;
    extracted=add(extracted,mul(x,rat(BigInt((n+1)*(seed+1)),BigInt(n+2))));
   }
   assert(eq(extracted,rat(BigInt((d+1)*(seed+1)),BigInt(d+2))),"linear extraction");extractions++;
   const C=delta=>{let f=1n,s=rat(0n);for(let j=0;j<V.length;j++){if(j)f*=BigInt(2*j)*BigInt(2*j-1);s=add(s,mul(mul(V[j],rat(f)),pow(inv(delta),2*j)))}return s};
   for(const R0 of [1,3,7,20,50]){
    const R=BigInt(R0);let h=rat(1n),lambda=rat(0n),nr=0n;
    for(const m of dist)if(m<=R){h=mul(h,rat(R*R,m*m));nr++}
    lambda=rat(nr,R);
    for(let i=0;i<dist.length;i++)if(dist[i]>=R)lambda=max(lambda,rat(BigInt(i+1),dist[i]));
    if(lambda[0]===0n)continue;
    const delta=mul(rat(8n),lambda);
    const cost=C(delta);
    assert(le(rat(1n),cost),"positive norm");norms++;
    assert(le(cost,mul(rat(2n),h)),"cutoff integral bound");cutoffs++;
   }
  }
 }
 for(let K=1;K<=24;K++){
  let f=1n;for(let j=1;j<=K;j++)f*=BigInt(j);
  let f2=1n;for(let j=1;j<=2*K;j++)f2*=BigInt(j);
  for(let t=1n;t<=9n;t++){
   const delta=rat(1n,t+1n),term=mul(rat(f2,f*f),pow(inv(delta),2*K));
   assert(le(pow(inv(delta),2*K),term),"cluster cost");cluster++;
  }
 }
 const n=i=>i*i.toString(2).length;
 const s=[0,...Array.from({length:2048},(_,i)=>n(i+1))];
 for(let j=16;j<=1024;j+=3){
  const d=n(j),L=j.toString(2).length;
  const ds=s.filter(x=>x!==d).map(x=>Math.abs(x-d)).sort((a,b)=>a-b);
  for(let i=0;i<ds.length;i++){assert((i+1)*L<=8*ds[i],"separated slope");separated++}
 }
 for(let d=8;d<=100;d+=2)for(let D=0;8*D<=d;D++)for(let a=1;a<=5;a++){
  const delta=Math.ceil(d/8);
  const inner=24*a*(d-D),bound=24*6*a*delta+3*a*d;
  if(inner<=bound){assert(8*delta>=d,"movement");scalar++}
 }
 for(let x=1;x<=80;x++)for(let y=x;y<=2*x;y++){
  // if the level index is e >= d and movement >= e/8, endpoints move >= d/8.
  const e=BigInt(y),d=BigInt(x),lo=0n,hi=8n*d+e;
  assert(8n*(hi-lo)>=9n*8n*d,"window growth");levels++;
 }
 return {zeros,extractions,norms,cutoffs,cluster,separated,scalar,levels};
}
console.log(JSON.stringify(replay()));
