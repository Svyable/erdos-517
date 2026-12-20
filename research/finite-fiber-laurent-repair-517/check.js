"use strict";
function check(){
const assert=require_placeholder=>{if(!require_placeholder)throw Error("assertion failed");count++};
let count=0;
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let t=a%b;a=b;b=t}return a||1n}
function f(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]}
const add=(a,b)=>f(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>f(a[0]*b[0],a[1]*b[1]),div=(a,b)=>f(a[0]*b[1],a[1]*b[0]),sq=a=>mul(a,a),abs=a=>a[0]<0n?neg(a):a,le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],sum=xs=>xs.reduce(add,f(0)),pow=(a,n)=>{let p=f(1);for(let k=0;k<Math.abs(n);k++)p=mul(p,a);return n<0?div(f(1),p):p};
let fixtures=0;
for(let roots of [[],[0],[1],[-2],[1,-1],[0,2,2],[1,-2,0],[-1,-1,2]])for(let h of [[1],[0,2],[-1,2,1],[2,-3,0,1]]){
fixtures++;let N=24,d=roots.length,r=f(3),p=[f(1)],e=[f(1)];
for(let a of roots){let q=Array(p.length+1).fill(f(0));for(let k=0;k<p.length;k++){q[k]=add(q[k],mul(f(-a),p[k]));q[k+1]=add(q[k+1],p[k])}p=q}
for(let n=1;n<=N;n++)e.push(div(sum(h.slice(0,n).map((v,j)=>mul(f(v),e[n-j-1]))),f(n)));
let a=Array.from({length:N+1},(_,n)=>sum(p.slice(0,n+1).map((v,j)=>mul(v,e[n-j]))));
for(let n=0;n<=N;n++){
let forward=sum(h.slice(0,n).map((v,j)=>mul(f(v),a[n-j-1])));
let backward=neg(sum(roots.filter(v=>v!==0).map(v=>sum(a.slice(0,n+1).map((ak,k)=>mul(ak,pow(f(v),k-n)))))));
assert(eq(mul(f(n-d),a[n]),add(forward,backward)));
}
for(let C=d+1;C<=12;C++){
let S=Array.from({length:N-C},(_,i)=>i+C+1).filter(n=>a[n][0]!==0n);
let S0=Array.from({length:C+1},(_,i)=>i).filter(n=>a[n][0]!==0n);
if(!S.length||!S0.length)continue;
let gap=S[0]-S0.at(-1),q=f(2),b=0,w=new Map(),prev=S0.at(-1);
for(let n of S){b+=Math.max(0,n-prev-2);w.set(n,pow(q,b));prev=n}
let W=j=>mul(sq(mul(f(h[j-1]||0),pow(r,j))),pow(q,2*Math.max(0,j-2)));
let A=f(0),B=f(0);
for(let n of S){
for(let v of S0){let j=n-v;A=add(A,sq(div(mul(mul(f(h[j-1]||0),pow(r,j)),w.get(n)),f(n-d))))}
for(let v of S.filter(v=>v<n)){let j=n-v;B=add(B,sq(div(mul(mul(f(h[j-1]||0),pow(r,j)),div(w.get(n),w.get(v))),f(n-d))))}
}
let X=div(sum(h.map((_,i)=>i+1>=gap?mul(f(Math.min(i+1,S0.length)),W(i+1)):f(0))),f((C+1-d)**2));
let U=sum(h.map((_,i)=>W(i+1))),Y=mul(U,sum(S.map(n=>f(1,(n-d)**2))));
assert(le(A,X));assert(le(B,Y));
let beta=sum(roots.map(v=>div(f(Math.abs(v)),sub(r,f(Math.abs(v))))));
let eps=div(beta,f(C+1-d));
let R=(n,v)=>{let j=v-n;if(j<=0)return f(0);let bj=sum(roots.map(a=>pow(f(a),j)));return div(mul(mul(bj,pow(r,-j)),div(w.get(n),w.get(v))),f(n-d))};
for(let n of S){assert(le(sum(S.map(v=>abs(R(n,v)))),eps));assert(le(sum(S.map(v=>abs(R(v,n)))),eps))}
}
}
for(let M=2;M<=30;M++){
let e=[f(1)];let h=Array.from({length:M},(_,i)=>add(f(i%2===0?1:-1),pow(f(2),-(i+1))));
for(let n=1;n<=M+1;n++)e.push(div(sum(h.slice(0,n).map((v,j)=>mul(v,e[n-j-1]))),f(n)));
let a=e.map((v,n)=>sub(v,n?div(e[n-1],f(2)):f(0)));
assert(eq(a[0],f(1)));assert(eq(a[1],f(1)));
for(let n=2;n<=M;n++)assert(eq(a[n],f(0)));
assert(eq(a[M+1],neg(div(add(f(M%2===0?1:-1),pow(f(2),-(M+1))),f(M+1)))));
}
return {fixtures,assertions:count};
}
console.log(JSON.stringify(check()));
