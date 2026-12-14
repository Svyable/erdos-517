'use strict';
function replay() {
 const abs=x=>x<0n?-x:x;
 const gcd=(a,b)=>b===0n?abs(a):gcd(b,a%b);
 const R=(a,b=1n)=>{if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]};
 const z=R(0n),o=R(1n),two=R(2n);
 const add=(a,b)=>R(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>R(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]),div=(a,b)=>R(a[0]*b[1],a[1]*b[0]),pow=(a,n)=>R(a[0]**BigInt(n),a[1]**BigInt(n)),le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a);
 const sum=xs=>xs.reduce(add,z);
 const assert=(b,m)=>{if(!b)throw Error(m)};
 const A=s=>div(mul(two,pow(s,2)),mul(add(o,s),add(o,mul(two,s))));
 const B=s=>div(sub(o,div(o,pow(add(o,s),2))),two);
 const Res=s=>div(mul(pow(s,4),add(mul(two,s),R(3n))),mul(mul(two,pow(add(o,s),4)),add(o,mul(two,s))));
 let laplace=0,completion=0,bounds=0,convolution=0,clipped=0,locks=0,geometric=0;
 for(let p=0n;p<=60n;p++)for(let q=1n;q<=23n;q++){
   const s=R(p,q),a=A(s),b=B(s),r=Res(s);
   assert(eq(a,add(sub(o,div(two,add(o,s))),div(o,add(o,mul(two,s))))),"Laplace square");
   assert(eq(mul(two,b),sub(o,div(o,pow(add(o,s),2)))),"Laplace cross");
   assert(eq(r,sub(a,mul(two,pow(b,2)))),"residual");
   laplace+=3;
   for(let j=-3n;j<=3n;j++){
     const u=R(j,q),e=add(sub(a,mul(R(4n),mul(b,u))),mul(two,pow(u,2)));
     assert(eq(e,add(r,mul(two,pow(sub(u,b),2)))),"least squares completion");completion++;
   }
   for(const t of [le(z,a),le(a,o),le(z,b),le(b,R(1n,2n)),le(b,s),le(z,r),le(r,a),le(r,mul(R(3n,2n),mul(pow(s,2),pow(b,2))))]){assert(t,"filter bound");bounds++;}
   if(le(s,o)){assert(le(div(s,R(4n)),b),"small-s lower");bounds++}
 }
 const C=(re,im=z)=>[re,im],cz=C(z),ca=(a,b)=>C(add(a[0],b[0]),add(a[1],b[1])),cm=(a,b)=>C(sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0]))),cc=a=>C(a[0],neg(a[1])),norm=a=>add(pow(a[0],2),pow(a[1],2)),ce=(a,b)=>eq(a[0],b[0])&&eq(a[1],b[1]);
 const get=(p,i)=>p.get(i)||cz;
 const conv=(p,q)=>{let t=new Map();for(const [i,a] of p)for(const[j,b]of q)t.set(i+j,ca(get(t,i+j),cm(a,b)));return t;};
 for(let seed=1;seed<=160;seed++){
   const p=new Map(),M=2+seed%7,H=R(1n,BigInt(1+seed%17));
   for(let m=1;m<=M;m++){
     const b=B(mul(H,R(BigInt(m)))),re=R(BigInt((seed*m+7)%13-6),BigInt(1+m)),im=R(BigInt((seed+3*m)%11-5),BigInt(2+m));
     const v=C(mul(div(b,two),im),neg(mul(div(b,two),re)));
     p.set(m,v);p.set(-m,cc(v));
   }
   const P2=conv(p,p),P4=conv(P2,P2),V=sum([...p.values()].map(norm)),W=sum([...P2.values()].map(norm));
   assert(ce(get(P2,0),C(V)),"second moment");assert(ce(get(P4,0),C(W)),"fourth moment");assert(le(pow(V,2),W),"fourth >= square second");convolution+=3;
   let full=cz;
   for(const[i,a]of p)for(const[j,b]of p)for(const[k,c]of p)if(p.has(-i-j-k))full=ca(full,cm(cm(a,b),cm(c,get(p,-i-j-k))));
   assert(ce(full,C(W)),"direct fourfold constant term");convolution++;
 }
 for(let seed=1;seed<=500;seed++){
   const vals=Array.from({length:2+seed%11},(_,i)=>pow(R(BigInt((seed*(i+2)+i*i)%37-18),BigInt(1+(i+seed)%9)),2));
   const weights=vals.map((_,i)=>R(BigInt(1+(seed+i*7)%13)));
   const total=sum(weights),E=f=>div(sum(vals.map((v,i)=>mul(weights[i],f(v)))),total);
   const V=E(v=>v),W=E(v=>pow(v,2)),T=E(v=>div(v,add(o,v)));
   assert(le(pow(V,2),mul(add(V,W),T)),"clipped Cauchy");clipped++;
 }
 for(let m=1;m<=6;m++)for(let L=1;L<=9;L++){
   const J=(L+1)*m,g=Array.from({length:J+1},()=>z);
   for(let l=1;l<=L;l++)g[l*m]=R(-1n,BigInt(l));
   const e=[o];for(let n=1;n<=J;n++){let t=z;for(let j=1;j<=n;j++)t=add(t,mul(mul(R(BigInt(j)),g[j]),e[n-j]));e.push(div(t,R(BigInt(n))))}
   for(let n=0;n<=J;n++){assert(eq(e[n],n===0?o:n===m?R(-1n):n===J?R(1n,BigInt(L+1)):z),"locked exponential");locks++}
 }
 // Saturation average: a finite partial sum of positive geometric-log Laplace terms.
 for(let p=1n;p<=17n;p++)for(let q=1n;q<=13n;q++){
   const s=R(p,q);let partial=z;
   for(let l=1n;l<=40n;l++){const L=R(l);partial=add(partial,div(o,mul(L,pow(add(o,mul(s,L)),2))));assert(le(partial,div(R(2n),pow(s,2))),"summable saturation charge");geometric++;}
 }
 return {laplace,completion,bounds,convolution,clipped,locks,geometric,total:laplace+completion+bounds+convolution+clipped+locks+geometric};
}
console.log(JSON.stringify(replay()));
