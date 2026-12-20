"use strict";
// Exact finite regressions only; not an analytic proof.
function replay(){
 const assert=(b)=>{if(!b)throw Error("assertion failed")};
 let counts={moments:0,variance:0,radix:0,energy:0,brackets:0,bandwidth:0,locks:0,masks:0,recovery:0,gaps:0};
 const sum=a=>a.reduce((s,x)=>s+x,0n);
 function choose(n,k){let v=1n;for(let i=1;i<=k;i++)v=v*BigInt(n-i+1)/BigInt(i);return v;}
 function expjet(g,K){const f=Array(K+1).fill(0n);f[0]=1n;for(let n=1;n<=K;n++)for(let i=1;i<=n;i++)f[n]+=choose(n-1,i-1)*g[i]*f[n-i];return f;}
 function logjet(f,K){const g=Array(K+1).fill(0n);for(let n=1;n<=K;n++){g[n]=f[n];for(let i=1;i<n;i++)g[n]-=choose(n-1,i-1)*g[i]*f[n-i];}return g;}
 // Finite binomial moment analogue, exact normalized weights; no analytic limit claimed.
 for(let n=1;n<=64;n++)for(let a=1;a<=5;a++)for(let b=1;b<=5;b++){
  const N=BigInt(n),A=BigInt(a),B=BigInt(b),D=A+B,Z=D**N;
  const w=Array.from({length:n+1},(_,k)=>choose(n,k)*A**BigInt(k)*B**BigInt(n-k));
  assert(sum(w)===Z);assert(sum(w.map((x,k)=>x*BigInt(k)))*D===N*A*Z);counts.moments+=2;
  assert(sum(w.map((x,k)=>x*(BigInt(k)*D-N*A)**2n))===N*A*B*Z);counts.variance++;
  const v=w.filter((_,k)=>8n*(BigInt(k)*D-N*A)**2n>=N*A*B);
  assert(sum(v.map(x=>x*x))<=sum(v)**2n);counts.variance++;
 }
 for(let seed=1;seed<=160;seed++){
  const L=1+seed%7,p=L+1+seed%13,K=3*p+seed%11;
  const g=Array(K+1).fill(0n);g[1]=1n;
  for(let n=2;n<=L;n++)g[n]=BigInt((n*n+seed)%7-3);
  const old=expjet(g,K),B=old.map((v,n)=>n<=L?v:0n),h=logjet(B,K);
  h[p]+=BigInt(1+seed%5);
  const f=expjet(h,K),lat=Array(K+1).fill(0n);lat[p]=BigInt(1+seed%5);
  const e=expjet(lat,K);
  for(let n=0;n<=K;n++){
    const a=n%p,b=Math.floor(n/p);
    assert(a+p*b===n&&a<p);counts.radix++;
    const target=a<=L?choose(n,a)*B[a]*e[n-a]:0n;
    assert(f[n]===target);counts.locks++;
    if(n<=L){assert(f[n]===old[n]);counts.locks++;}
    if(a>L){assert(f[n]===0n);counts.masks++;}
  }
  const H=K,J=H+8;while(h.length<=J)h.push(0n);
  for(let n=H+1;n<=J;n++){const v=expjet(h,n)[n];if(v===0n)h[n]=1n;assert(expjet(h,n)[n]!==0n);counts.recovery++;}
  const next=expjet(h,J);for(let n=0;n<=H;n++){assert(next[n]===f[n]);counts.locks++;}
  const u=Array.from({length:L+1},(_,i)=>BigInt((i+seed)%9-4));
  const v=Array.from({length:6},(_,i)=>BigInt((i*i+seed)%11-5));
  for(let r=1n;r<=3n;r++){
    const uv=Array(p*5+L+1).fill(0n);
    for(let a=0;a<=L;a++)for(let b=0;b<6;b++)uv[a+p*b]=u[a]*v[b];
    const x=sum(u.map((a,n)=>a*a*r**BigInt(n)));
    const y=sum(v.map((a,n)=>a*a*r**BigInt(p*n)));
    assert(sum(uv.map((a,n)=>a*a*r**BigInt(n)))===x*y);counts.energy++;
  }
 }
 for(let j=8n;j<=160n;j++){
  const p=j*j/8n,C=2n**j;
  assert(8n*p<=j*j);assert(8n*p<=C);counts.brackets+=2;
  assert(27n*C+32n*p<32n*C);assert(35n*C>32n*C);counts.brackets+=2;
  assert(9n*2n<49n);assert(6n**8n>2n*5n**8n);counts.brackets+=2;
  for(const k of [j,j+p/2n,j+p]){
    assert(8n*p<=k*k);assert(3n*k**3n>=24n*k*p);counts.bandwidth+=2;
  }
  assert(2n*5n**2n<8n**2n);counts.bandwidth++;
  for(let s=1n;s<=8n;s++)if(p>=2n**s){assert(2n**s<=p);counts.gaps++;}
 }
 return counts;
}
console.log(JSON.stringify(replay()));
