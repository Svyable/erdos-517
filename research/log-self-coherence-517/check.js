'use strict';
const check=function check(){
 const assert=(p,m)=>{if(!p)throw Error(m)};
 const z=[0n,0n],add=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[0],-a[1]],
 mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],
 conj=a=>[a[0],-a[1]],eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],
 abs=a=>a<0n?-a:a,sq=a=>a[0]*a[0]+a[1]*a[1],tax=a=>abs(a[0])+abs(a[1]),
 sum=a=>a.reduce(add,z),sumN=a=>a.reduce((x,y)=>x+y,0n),
 energy=a=>sumN(a.map(sq)),l1=a=>sumN(a.map(tax)),
 at=(a,n)=>n>=0&&n<a.length?a[n]:z,
 conv=(a,b,n)=>sum(a.map((v,i)=>mul(v,at(b,n-i)))),
 range=(a,b)=>Array.from({length:Math.max(0,b-a+1)},(_,i)=>a+i);
 let seed=314159n;
 const rand=n=>{seed=48271n*seed%2147483647n;return Number(seed%BigInt(n))};
 const randomZ=()=>[BigInt(rand(9)-4),BigInt(rand(9)-4)];
 let counts={fixtures:0,forbidden:0,lowTransport:0,square:0,cubic:0,binomial:0};
 for(let t=0;t<600;t++){
   const N=2+rand(20),d=rand(N+1);
   const u=range(0,2*N+5).map(()=>rand(3)?z:randomZ());u[0]=[1n,0n];
   const h=range(0,2*N).map(randomZ);h[0]=z;
   if(t%2===0){for(const n of range(1,2*N)){if(n>N+d&&rand(4))h[n]=neg(sum(range(1,n).map(i=>mul(at(u,i),h[n-i]))));}}
   const b=h.map((v,i)=>i>=N?v:z),low=h.map((v,i)=>i<N?v:z),tail=u.map((v,i)=>i>d?v:z);
   const E=energy(b),J=energy(low),L=l1(u.slice(0,d+1)),e=l1(tail);
   let K=0,bad2=0n,other2=0n;
   for(const n of range(0,u.length+b.length-2)){
     const c=conv(u,b,n);
     if(n>=N+d&&n<=2*N){
       const comp=conv(u,low,n),v=conv(u,h,n);
       assert(eq(comp,conv(tail,low,n)),'low-mode transport');counts.lowTransport++;
       if(eq(v,z)){assert(eq(c,neg(comp)),'forbidden identity');bad2+=sq(c);counts.forbidden++;continue}
       K++;
     }
     other2+=sq(c);
   }
   const max=b.reduce((m,v)=>sq(v)>m?sq(v):m,0n);
   const A=BigInt(K+2*d)*L*L*max,B=e*e*E;
   assert(bad2<=e*e*J,'forbidden square budget');
   const excess=other2-A-B;
   assert(excess<=0n||excess*excess<=4n*A*B,'other disjoint square budget');
   counts.square+=2;
   const den=range(1,N).reduce((p,l)=>p*BigInt(l),1n);
   let pair=0n,triple=0n;
   for(const l of range(1,N)){
     const C=sum(range(N,2*N-l).map(j=>mul(h[j+l],conj(h[j]))));
     pair+=(den/BigInt(l))*mul(h[l],conj(C))[0];
     for(const j of range(N,2*N-l))triple+=(den/BigInt(l))*mul(mul(h[l],h[j]),conj(h[j+l]))[0];
     counts.cubic++;
   }
   assert(pair===triple,'signed cubic correlation');counts.fixtures++;
 }
 for(const N of [2,3,4,5,8,10,16,24,32,64]){
   const q=BigInt((N+1)**2),p=q-1n;
   const denom=range(1,N).reduce((a,l)=>a*BigInt(l),1n);
   const Rpow=k=>p**BigInt(k)*q**BigInt(4*N-k);
   const E=sumN(range(N,2*N).map(j=>Rpow(2*j)));
   let num=0n;
   for(const l of range(1,N)){
     num+=(denom/BigInt(l))*p**BigInt(2*l)*q**BigInt(2*N-2*l)*sumN(range(N,2*N-l).map(j=>Rpow(2*j)));
   }
   const H=sumN(range(1,N).map(l=>denom/BigInt(l))),Q=q**BigInt(2*N);
   assert(num<=H*E*Q,'upper harmonic bound');
   const lowerNum=H*BigInt(N+1)-BigInt(N)*denom;
   assert(num*BigInt(N+1)*q**BigInt(6*N)>=lowerNum*p**BigInt(6*N)*E*Q,'lower harmonic bound');
   counts.binomial+=2;
 }
 return counts;
};
console.log(JSON.stringify(check()));
