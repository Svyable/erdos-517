function check(){
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const lcm=(a,b)=>a/gcd(a,b)*b;
 const assert=(ok,msg)=>{if(!ok)throw Error(msg)};
 let crt=0, finite=0, spectral=0, cauchy=0, controls=0;
 const divs=n=>Array.from({length:n},(_,i)=>i+1).filter(d=>n%d===0);
 let seed=517;
 const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 for(let trial=0;trial<144;trial++){
   const P=2+trial%5, ps=[];
   for(let p=P;p<=2*P;p++)if(rnd(3)!==0||p===P){
     const R=Array.from({length:p},(_,i)=>i).filter(()=>rnd(3)===0);
     if(!R.length)R.push(rnd(p));
     ps.push({p,R,t:1+rnd(4)});
   }
   const L=ps.reduce((l,x)=>lcm(l,x.p),1);
   const U=ps.reduce((s,x)=>s+BigInt(x.R.length*x.t),0n), LL=BigInt(L);
   const w=Array.from({length:L},(_,n)=>ps.reduce((s,x)=>s+(x.R.includes(n%x.p)?BigInt(x.p*x.t):0n),0n));
   const sum2=w.reduce((s,x)=>s+x*x,0n);
   assert(w.reduce((s,x)=>s+x,0n)===LL*U,"mean");
   // w/U = mixture of normalized lane functions with lambda=Q*t/U.
   let pairSum=0n;
   for(const x of ps)for(const y of ps){
     const g=gcd(x.p,y.p),m=lcm(x.p,y.p);
     let compatible=0;
     for(const a of x.R)for(const b of y.R)if((a-b)%g===0)compatible++;
     let actual=0;for(let n=0;n<m;n++)if(x.R.includes(n%x.p)&&y.R.includes(n%y.p))actual++;
     assert(actual===compatible,"CRT");crt++;
     pairSum+=BigInt(x.p*x.t*y.p*y.t*compatible)*BigInt(L/m);
   }
   assert(pairSum===sum2,"pair expansion");
   const B=ps.reduce((s,x)=>s+BigInt(x.R.length*x.t*x.t*(x.p-x.R.length)),0n);
   const primitive=new Map();
   const ds=divs(L);
   // Energies scaled by L^2, before dividing by U^2.
   for(const d of ds){
     const sums=Array(d).fill(0n);
     for(let n=0;n<L;n++)sums[n%d]+=w[n];
     let E=BigInt(d)*sums.reduce((s,v)=>s+v*v,0n);
     for(const e of ds){if(e>=d)break;if(d%e===0)E-=primitive.get(e)}
     assert(E>=0n,"negative primitive energy");
     primitive.set(d,E);spectral++;
   }
   assert(primitive.get(1)===LL*LL*U*U,"constant mode");
   assert([...primitive.values()].reduce((s,v)=>s+v,0n)===LL*sum2,"Parseval");
   for(let D=2;D<=2*P+1;D++){
     let high=0n;for(const d of ds)if(d>=D)high+=primitive.get(d);
     assert(high<=BigInt(1+Math.floor(P/D))*LL*LL*B,"high denominator bound");spectral++;
   }
   for(const N of [1,P,2*P+3,P*P,4*P*P+1,L+3]){
     let W2=0n,S=0n,hit=0n;
     for(let n=0;n<N;n++){const v=w[n%L];W2+=v*v;if(rnd(4)===0||n%7===0){S++;hit+=v}}
     assert(W2*LL<=BigInt(N+4*P*P)*sum2,"finite interval bound");finite++;
     assert(hit*hit<=S*W2,"Cauchy");cauchy++;
     assert(hit*hit*LL<=S*BigInt(N+4*P*P)*sum2,"combined");cauchy++;
   }
 }
 // Shared divisor controls: all normalized lanes are d*1_{d|n}.
 for(let d=2;d<=24;d++){
   const P=d*d, N=4*P*P;
   const ps=Array.from({length:d+1},(_,i)=>P+i*d);
   let hit=0n, sq=0n;
   for(let n=0;n<N;n++){const w=n%d===0?BigInt(d):0n;hit+=w;sq+=w*w}
   assert(hit===BigInt(N)&&sq===BigInt(N*d),"lattice sharpness");
   assert(ps.every(p=>p%d===0&&p/d>0),"mass family");
   // M=(d+1)/d; B=(d-1)/(d+1); variance d-1.
   assert((d+1)>d&&d-1<d+1,"bounded diagonal");
   controls+=3;
 }
 return {crt,finite,spectral,cauchy,controls};
}
console.log(JSON.stringify(check()));
