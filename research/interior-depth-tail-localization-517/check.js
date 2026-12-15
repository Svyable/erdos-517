'use strict';
function replay(){
const abs=x=>x<0n?-x:x, max=(a,b)=>a>b?a:b,min=(a,b)=>a<b?a:b;
const assert=(b,m)=>{if(!b)throw Error(m)};
const mul=(a,b)=>{const c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c};
const polynomial=roots=>roots.reduce((p,a)=>mul(p,[-a,1n]),[1n]);
const prod=a=>a.reduce((x,y)=>x*y,1n),pow=(a,n)=>a**BigInt(n);
const mass=(roots,r0)=>polynomial(roots).reduce((s,c,i)=>s+abs(c)*pow(r0,i),0n);
let depth=0,retained=0,union=0,tail=0,recurrence=0,anchor=0;
for(let seed=1;seed<=120;seed++){
 const sets=Array.from({length:2+seed%3},(_,j)=>Array.from({length:3+(seed+j)%5},(_,i)=>{let a=BigInt(1+(seed*(i+1)+j*(i+2))%8);return (seed+i+j)%2?-a:a}));
 const counts=new Map();let total=0,pairs=0;
 for(const roots of sets){total+=roots.length;const c=new Map();for(const a of roots)c.set(a,(c.get(a)||0)+1);for(const [a,k] of c)counts.set(a,Math.max(k,counts.get(a)||0));}
 for(let i=0;i<sets.length;i++)for(let j=i+1;j<sets.length;j++)for(const a of new Set(sets[i]))pairs+=Math.min(sets[i].filter(x=>x===a).length,sets[j].filter(x=>x===a).length);
 const rootsU=[...counts].flatMap(([a,k])=>Array(k).fill(a)),dl=total-pairs;
 for(let r0=1n;r0<=4n;r0++)for(let r=r0+1n;r<=r0+4n;r++){
  let ML=1n;
  for(const roots of sets){
   const d=roots.length,L=mass(roots,r0);ML*=L;
   const capped=prod(roots.map(a=>min(r,max(r0,abs(a)))));
   const uncapped=prod(roots.map(a=>min(r,abs(a))));
   assert(uncapped<=capped&&capped<=L,"depth");depth++;
   const omitted=roots.filter(a=>abs(a)>=r).length;
   assert(pow(r,omitted)*pow(r0,d-omitted)<=L,"retained");retained++;
  }
  if(dl>=0){
   const D=rootsU.length,capped=prod(rootsU.map(a=>min(r,max(r0,abs(a)))));
   assert(D>=dl,"degree union");
   assert(capped*pow(r,dl)*pow(r0,total-dl)<=pow(r,D)*ML,"union depth");union++;
  }
 }
}
for(let a=1n;a<=8n;a++)for(let b=a+1n;b<=a+8n;b++)for(let n=1;n<=30;n++){
 // Finite geometric sum with q=a^2/b^2, multiplied by b^(2n).
 const A=a*a,B=b*b;
 let S=0n;for(let k=1;k<=n;k++)S+=pow(A,k)*pow(B,n-k);
 assert((B-A)*S===A*(pow(B,n)-pow(A,n)),"geometric exact");
 assert((B-A)*S<=A*pow(B,n),"tail bound");tail++;
}
for(let L=1;L<=80;L++){
 // h_n = H_n/n!, exact integer recurrence.
 let fact=[1n];for(let n=1;n<=L+30;n++)fact.push(fact[n-1]*BigInt(n));
 let H=[1n];
 for(let n=1;n<=L+30;n++){
  let s=0n;for(let k=1;k<=Math.min(n,L);k++)s-=H[n-k]*(fact[n-1]/fact[n-k]);H.push(s);
  if(n===1)assert(H[n]===-1n,"first");
  else if(n<=L)assert(H[n]===0n,"blank");
  else if(n===L+1)assert(H[n]===fact[L],"first repair");
  if(n>L)assert(abs(H[n])<fact[n],"maximal term");
  recurrence++;
 }
}
const D=Array.from({length:5},(_,i)=>2n**(2n**BigInt(i+1)));
const C=[-1n];
for(let i=1;i<D.length;i++)C.push(C[i-1]-BigInt(i)*(D[i]-D[i-1]));
const line=(c,n,v)=>4n*c+n*v;
for(let i=0;i<D.length-1;i++){
 const j=BigInt(i+1);
 for(let v=4n*(j-1n);v<4n*j;v++){
  for(let k=0;k<D.length;k++){
   assert(line(C[k],D[k],v)<=line(C[i],D[i],v),"anchor max");
   if(k>i)assert(line(C[k],D[k],v)<=line(C[i+1],D[i+1],v),"tail anchor");
   anchor++;
  }
  for(let k=0;k<D.length-1;k++){
   const gap=D[k+1]-D[k];const candidates=[D[k]+1n,D[k]+gap/2n,D[k+1]-1n];
   for(const n of candidates){
    const c=C[k+1]+(D[k+1]-n)*BigInt(k)-1n;
    assert(line(c,n,v)<line(C[i],D[i],v),"hidden support");
    if(n>D[i])assert(line(c,n,v)<line(C[i+1],D[i+1],v),"hidden tail");
    anchor++;
   }
  }
 }
}
return {depth,retained,union,tail,recurrence,anchor};
}
console.log(JSON.stringify(replay()));
