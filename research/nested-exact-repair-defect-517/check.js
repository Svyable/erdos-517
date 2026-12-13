'use strict';
function replay(){
const p=101;
const mod=x=>((x%p)+p)%p;
const trim=a=>{a=a.map(mod);while(a.length&&a[a.length-1]===0)a.pop();return a};
const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)+(b[i]||0)));
const neg=a=>a.map(x=>mod(-x));
const sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>{if(!a.length||!b.length)return [];const c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=mod(c[i+j]+a[i]*b[j]);return trim(c)};
const scale=(a,k)=>trim(a.map(x=>x*k));
const inv=a=>{for(let i=1;i<p;i++)if(mod(a*i)===1)return i;throw Error("zero inverse")};
const pow=(a,n)=>{let r=[1];for(let i=0;i<n;i++)r=mul(r,a);return r};
const divrem=(a,b)=>{if(!b.length)throw Error("zero divisor");let r=trim(a),q=[];while(r.length>=b.length&&r.length){let n=r.length-b.length,c=mod(r[r.length-1]*inv(b[b.length-1]));let t=Array(n).fill(0).concat(c);q=add(q,t);r=sub(r,mul(t,b));}return [q,r]};
const bezout=(a,b)=>{let r0=a,r1=b,s0=[1],s1=[],t0=[],t1=[1];while(r1.length){const [q,r]=divrem(r0,r1);[r0,r1]=[r1,r];[s0,s1]=[s1,sub(s0,mul(q,s1))];[t0,t1]=[t1,sub(t0,mul(q,t1))];}if(r0.length!==1)throw Error("not coprime");const c=inv(r0[0]);return [scale(s0,c),scale(t0,c)]};
const eq=(a,b)=>!sub(a,b).length;
const divisible=(a,b)=>!divrem(a,b)[1].length;
const assert=(b,m)=>{if(!b)throw Error(m)};
let lifts=0,bezoutChecks=0,oldChecks=0,jetChecks=0,newChecks=0,unitChecks=0;
for(let seed=1;seed<=60;seed++){
let old=[1],g=[1,seed],locks=[];
for(let k=0;k<5;k++){
const jet=pow([0,1],2+k+seed%5);
const alpha=1+2*k,beta=alpha+1;
const T=mul(pow([-alpha,1],1+(seed+k)%4),pow([-beta,1],1+(seed+2*k)%3));
const A=mul(jet,old);
const [u,v]=bezout(A,T);
assert(eq(add(mul(A,u),mul(T,v)),[1]),"Bezout");bezoutChecks++;
const j=3+k+seed%7,c=1+seed%17;
const target=scale(pow([0,1],j),c);
const gn=add(g,mul(A,mul(u,sub(target,g))));
assert(divisible(sub(gn,g),jet),"Taylor lock");jetChecks++;
assert(divisible(sub(gn,g),old),"old product lock");oldChecks++;
assert(divisible(sub(gn,target),T),"new jet lock");newChecks++;
for(const [Ti,ti] of locks){assert(divisible(sub(gn,ti),Ti),"earlier jets");oldChecks++}
const [iu,iv]=bezout(target,T);
assert(eq(add(mul(target,iu),mul(T,iv)),[1]),"repair monomial unit");unitChecks++;
locks.push([T,target]);old=mul(old,T);g=gn;lifts++;
}
}
return {lifts,bezoutChecks,jetChecks,oldChecks,newChecks,unitChecks};
}
console.log(JSON.stringify(replay()));
