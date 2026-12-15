'use strict';
function replay() {
const prime=101, mod=x=>((x%prime)+prime)%prime;
const trim=a=>{a=a.map(mod);while(a.length&&a[a.length-1]===0)a.pop();return a};
const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)+(b[i]||0)));
const sub=(a,b)=>add(a,b.map(x=>-x));
const mul=(a,b)=>{if(!a.length||!b.length)return [];let c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=mod(c[i+j]+a[i]*b[j]);return trim(c)};
const inv=x=>{for(let j=1;j<prime;j++)if(mod(j*x)===1)return j;throw Error("zero inverse")};
const monic=a=>a.length?a.map(x=>mod(x*inv(a[a.length-1]))):[];
const divrem=(a,b)=>{if(!b.length)throw Error("zero divisor");let q=[],r=trim(a);while(r.length>=b.length&&r.length){let j=r.length-b.length,c=mod(r[r.length-1]*inv(b[b.length-1]));const t=Array(j).fill(0).concat(c);q=add(q,t);r=sub(r,mul(t,b))}return[q,r]};
const gcd=(a,b)=>{while(b.length){let r=divrem(a,b)[1];a=b;b=r}return monic(a)};
const assert=(x,m)=>{if(!x)throw Error(m)};
let seed=3819;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
let pairs=0,unions=0,clusters=0,shared=0,owners=0,contractions=0,supported=0,windows=0,annihilations=0,pointwise=0;
function sectionCheck(a,ds,N,W){
let ts=ds.map(d=>trim(a.slice(0,d+1))), loss=0,L=[1];
for(let i=0;i<ts.length;i++){
for(let j=0;j<i;j++){const g=gcd(ts[i],ts[j]);let b=ds[j]+1;while(!a[b])b++;assert(g.length-1<=ds[i]-b,"gcd gap");loss+=g.length-1;pairs++;}
const g=gcd(L,ts[i]),[q,rem]=divrem(ts[i],g);assert(!rem.length,"lcm division");L=monic(mul(L,q));
}
assert(L.length-1>=ds.reduce((a,b)=>a+b,0)-loss,"union loss");
assert(L.length-1>=ds.length*N-ds.length*(ds.length-1)*W/2,"union width");unions++;
return L.length-1;
}
for(let trial=0;trial<100;trial++){
let N=12+rnd(29),k=1+rnd(N),a=Array(2*N).fill(0),ds=[];
a[0]=1;while(ds.length<k){let d=N+rnd(N);if(!a[d]){a[d]=1+rnd(100);ds.push(d)}}ds.sort((a,b)=>a-b);
const h=Math.ceil(Math.sqrt(k)),l=Math.floor(k/h),bins=Array.from({length:h},()=>[]);
for(const d of ds)bins[Math.min(h-1,Math.floor((d-N)*h/N))].push(d);
const selected=bins.find(b=>b.length>=l).slice(0,l),W=selected.at(-1)-selected[0];
assert(W<=N/h,"bin width");assert(sectionCheck(a,selected,N,W)>=l*N/2,"cluster");clusters++;
}
for(let m=1;m<=8;m++){let T=[1];for(let i=0;i<m;i++)T=mul(T,[-1,1]);let a=add(T,Array(m+1).fill(0).concat(T));const ds=[m,2*m+1];assert(gcd(T,a).length-1===m,"shared repeated");sectionCheck(a,ds,m,m+1);shared++}
for(let q=0;q<200;q++){const a=Array.from({length:1+rnd(12)},()=>rnd(20)),max=Math.max(...a),o=a.indexOf(max);assert(a.reduce((x,y)=>x+y,0)===max+a.reduce((x,y,i)=>x+(i===o?0:Math.min(y,max)),0),"owner");owners++}
const bgcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
const R=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b===0n)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let g=bgcd(a,b);return[a/g,b/g]};
const Z=R(0),ONE=R(1),ra=(x,y)=>R(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),rn=x=>[-x[0],x[1]],rs=(x,y)=>ra(x,rn(y)),rm=(x,y)=>R(x[0]*y[0],x[1]*y[1]),sq=x=>rm(x,x),ab=x=>x[0]<0n?rn(x):x,le=(x,y)=>x[0]*y[1]<=y[0]*x[1],sum=xs=>xs.reduce(ra,Z),energy=xs=>sum(xs.map(sq));
const pmul=(a,b)=>{const c=Array(a.length+b.length-1).fill(Z);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=ra(c[i+j],rm(a[i],b[j]));return c};
function bcoeff(roots,n){let num=[ONE],den=[ONE];for(const r of roots){num=pmul(num,[rn(r),ONE]);den=pmul(den,[ONE,rn(r)])}let c=[];for(let i=0;i<n;i++){let t=num[i]||Z;for(let j=1;j<den.length&&j<=i;j++)t=rs(t,rm(den[j],c[i-j]));c.push(t)}return{c,num};}
const sqrtTriangle=(a,b,c)=>{const d=rs(a,ra(b,c));return le(d,Z)||le(sq(d),rm(R(4),rm(b,c)))};
for(let trial=0;trial<120;trial++){
const roots=Array.from({length:1+rnd(5)},()=>R((rnd(2)?1:-1)*(1+rnd(3)),4));
const len=8+rnd(12),{c:B,num}=bcoeff(roots,len+roots.length+4),p=ab(B[0]),x=Array.from({length:len},()=>R(rnd(3)?rnd(13)-6:0));
if(x.every(t=>!t[0]))x[0]=ONE;
const cx=x.map((_,i)=>sum(x.slice(i).map((v,j)=>rm(v,B[j]))));
assert(le(energy(cx),energy(x)),"contraction");contractions++;
const delta=x.map((v,i)=>rs(v,rm(B[0],cx[i]))),sel=delta.filter((_,i)=>x[i][0]!==0n);
assert(le(rm(sq(rs(ONE,p)),energy(x)),energy(sel)),"support floor");supported++;
for(let i=0;i<len;i++){
let lhs=energy(x.slice(0,i+1)),tail=energy(x.slice(i+1)),d=energy(delta.slice(0,i+1).filter((_,j)=>x[j][0]!==0n));
assert(sqrtTriangle(rm(sq(rs(ONE,p)),lhs),rm(sq(p),tail),d),"window floor");windows++;
let H=x.slice(i),def=delta[i];assert(sqrtTriangle(sq(H[0]),sq(def),rm(sq(p),energy(H))),"pointwise");pointwise++;
}
let H=pmul(num,[R(2),R(-3),R(1)]),ell=rs(H[0],rm(B[0],sum(H.map((v,j)=>rm(v,B[j])))));
assert(ell[0]===0n,"exact full multiplicity cancellation");assert(le(sq(H[0]),rm(sq(p),energy(H))),"zero defect energy");annihilations++;
}
return {pairs,unions,clusters,shared,owners,contractions,supported,windows,pointwise,annihilations};
}
console.log(JSON.stringify(replay()));
