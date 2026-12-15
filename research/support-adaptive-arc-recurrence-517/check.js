'use strict';
function replay(){
const assert=(b,m)=>{if(!b)throw Error(m)};
const Z=[0n,0n], O=[1n,0n], add=(a,b)=>[a[0]+b[0],a[1]+b[1]], neg=a=>[-a[0],-a[1]], mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]], eq=(a,b)=>a[0]===b[0]&&a[1]===b[1], abs=x=>x<0n?-x:x, norm1=a=>abs(a[0])+abs(a[1]);
const binom=(n,k)=>{let b=1n;for(let i=1;i<=k;i++)b=b*BigInt(n-i+1)/BigInt(i);return b};
const phases=[O,[0n,1n],[-1n,0n],[0n,-1n]];
let recurrence=0,envelope=0,alias=0,scalar=0,occupation=0,locked=0;
for(let seed=0;seed<200;seed++){
 const k=1+seed%9,L=13*k+seed%8;
 const roots=Array.from({length:k},(_,i)=>phases[(seed+i*(1+seed%4)+i*i)%4]);
 let D=[O];
 for(const z of roots){
  const next=Array(D.length+1).fill(Z);
  for(let j=0;j<D.length;j++){next[j]=add(next[j],D[j]);next[j+1]=add(next[j+1],neg(mul(z,D[j])))}
  D=next;
 }
 for(let i=0;i<=k;i++){assert(norm1(D[i])<=binom(k,i),"elementary symmetric bound");envelope++}
 const b=[O];
 for(let j=1;j<=L;j++){let x=Z;for(let i=1;i<=Math.min(k,j);i++)x=add(x,neg(mul(D[i],b[j-i])));b.push(x);assert(norm1(x)<=binom(j+k-1,k-1),"homogeneous bound");envelope++}
 const c=[];
 for(let i=0;i<k;i++){let x=Z;for(let r=i;r<k;r++)x=add(x,mul(D[r-i],b[L-r]));c.push(x)}
 const R=BigInt(k)*2n**BigInt(k)*binom(L+k-1,k-1);
 assert(c.reduce((s,z)=>s+norm1(z),0n)<=R,"recurrence coefficient sum");envelope++;
 for(let n=0;n<k;n++){
  let power=O,sum=Z;
  for(let i=0;i<k;i++){sum=add(sum,mul(c[i],power));power=mul(power,roots[n])}
  for(let i=k;i<L;i++)power=mul(power,roots[n]);
  assert(eq(sum,power),"recurrence basis");recurrence++;
 }
 if(new Set(roots.map(z=>z.join(","))).size<k)alias++;
}
for(let x=64n;x<=4096n;x+=64n){
 // Scalar entropy bounds multiplied through by 64.
 for(let j=0n;j<=x/32n;j+=1n+ x/256n){
  let r=x/64n,w=x/64n,l=x/64n;
  const lower64=16n*x-128n*j-64n*w,upper64=64n*l+128n*r;
  assert(lower64>=11n*x&&upper64<=3n*x&&lower64>upper64,"entropy contradiction");scalar++;
 }
}
for(let N=128;N<=8192;N*=2){
 const S=Array.from({length:128},(_,i)=>[N+i*N/128,N+(i+1)*N/128]);
 assert(S[0][0]===N&&S[127][1]===2*N,"occupation cover");
 for(let i=0;i<128;i++){
  const [a,b]=S[i];assert(64*(b-a)<a,"degree subinterval");if(i)assert(S[i-1][1]===a,"adjacent");occupation++;
 }
}
for(let k=2;k<=15;k++)for(let M=k;M<=k+20;M++){
 // factorial-scaled Taylor coefficients of exp(-(k-1) sum_{l<=M} z^l/l)
 const fac=[1n];for(let n=1;n<=M+1;n++)fac.push(fac[n-1]*BigInt(n));
 const H=[1n];
 for(let n=1;n<=M+1;n++){
  let h=0n;for(let l=1;l<=Math.min(M,n);l++)h-=BigInt(k-1)*H[n-l]*(fac[n-1]/fac[n-l]);H.push(h);
  if(n<=M){let expect=n<=k-1?((-1n)**BigInt(n))*binom(k-1,n)*fac[n]:0n;assert(h===expect,"locked jet");locked++}
 }
 assert(H[M+1]===BigInt(k-1)*fac[M],"first repair");locked++;
}
return {recurrence,envelope,alias,scalar,occupation,locked};
}
console.log(JSON.stringify(replay()));
