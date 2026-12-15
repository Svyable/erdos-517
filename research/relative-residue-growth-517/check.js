'use strict';
function replay(){
  const assert=(b,m)=>{if(!b)throw Error(m)};
  const binom=(n,k)=>{if(k<0||k>n)return 0n;k=Math.min(k,n-k);let b=1n;for(let i=1;i<=k;i++)b=b*BigInt(n-i+1)/BigInt(i);return b};
  const Z=[0n,0n],O=[1n,0n],units=[O,[0n,1n],[-1n,0n],[0n,-1n]];
  const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[0],-a[1]],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],abs=x=>x<0n?-x:x,norm=a=>abs(a[0])+abs(a[1]);
  let recurrence=0,envelope=0,aliases=0,radix=0,jet=0,order=0,late=0,lock=0,marginal=0;
  for(let seed=0;seed<160;seed++){
    const k=1+seed%10,L=16*k;
    const roots=Array.from({length:k},(_,i)=>units[(seed+i*(1+seed%4)+i*i)%4]);
    let D=[O];
    for(const z of roots){
      const next=Array(D.length+1).fill(Z);
      for(let j=0;j<D.length;j++){next[j]=add(next[j],D[j]);next[j+1]=add(next[j+1],neg(mul(z,D[j])))}
      D=next;
    }
    for(let i=0;i<=k;i++){assert(norm(D[i])<=binom(k,i),"elementary envelope");envelope++}
    const b=[O];
    for(let j=1;j<=L;j++){
      let x=Z;for(let i=1;i<=Math.min(k,j);i++)x=add(x,neg(mul(D[i],b[j-i])));
      b.push(x);assert(norm(x)<=binom(j+k-1,k-1),"inverse envelope");envelope++;
    }
    const q=[];
    for(let i=0;i<k;i++){
      let x=Z;for(let j=i;j<k;j++)x=add(x,mul(D[j-i],b[L-j]));q.push(x);
    }
    const R=BigInt(k)*2n**BigInt(k)*binom(L+k-1,k-1);
    assert(q.reduce((s,z)=>s+norm(z),0n)<=R&&R<=512n**BigInt(k),"arc envelope");envelope++;
    for(const root of roots){
      let power=O,sum=Z;
      for(let i=0;i<k;i++){sum=add(sum,mul(q[i],power));power=mul(power,root)}
      for(let i=k;i<L;i++)power=mul(power,root);
      assert(eq(sum,power),"basis recurrence");recurrence++;
    }
    if(new Set(roots.map(z=>z.join(","))).size<k)aliases++;
  }
  const expjet=(g,N)=>{
    const f=Array(N+1).fill(0n);f[0]=1n;
    const nonzero=[];for(let i=1;i<=N;i++)if(g[i])nonzero.push(i);
    for(let n=1;n<=N;n++)for(const k of nonzero){if(k>n)break;f[n]+=binom(n-1,k-1)*g[k]*f[n-k]}
    return f;
  };
  const logjet=(f,N)=>{
    assert(f[0]===1n,"unit jet");const g=Array(N+1).fill(0n);
    for(let n=1;n<=N;n++){let v=f[n];for(let k=1;k<n;k++)v-=binom(n-1,k-1)*g[k]*f[n-k];g[n]=v}
    return g;
  };
  const product=(f,h,N)=>Array.from({length:N+1},(_,n)=>{
    let v=0n;for(let j=0;j<=n;j++)v+=binom(n,j)*(f[j]??0n)*(h[n-j]??0n);return v;
  });
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  for(let p=2;p<=10;p++)for(const q of [p+1,p+2,4*p+1,14*p+1]){
    if(gcd(p,q)!==1)continue;
    const N=p*(12+1)-1,extent=Math.max(N,(p-1)*q);
    const g=Array(extent+1).fill(0n);g[q]=1n;const b=expjet(g,extent);
    const h=Array(extent+1).fill(0n);h[p]=2n;const hExp=expjet(h,extent);
    const f=expjet(g.map((v,i)=>v+h[i]),extent);
    const prod=product(b,hExp,extent);
    const firstB=Array(p).fill(Infinity),firstF=Array(p).fill(Infinity);
    let count=0;const lane=Array(p).fill(0);
    for(let n=0;n<=extent;n++){
      const a=n%p,j=Math.floor(n/p);
      assert(a+p*j===n&&a>=0&&a<p,"radix");radix++;
      assert(f[n]===prod[n],"harmonic factor convolution");jet++;
      if(b[n])firstB[a]=Math.min(firstB[a],j);
      if(f[n])firstF[a]=Math.min(firstF[a],j);
      if(n<=N&&f[n]){count++;lane[a]++}
    }
    for(let a=0;a<p;a++){
      const j=Array.from({length:p},(_,i)=>i).find(i=>(i*q)%p===a);
      assert(firstB[a]===firstF[a]&&firstB[a]===(j*q-a)/p,"first lane order");order++;
      if(q>N&&a!==0){assert(lane[a]===0&&firstB[a]>12,"late return");late++;order++}
    }
    assert(count===lane.reduce((x,y)=>x+y,0),"lane partition");radix++;
    if(q>N){assert(count===13,"pure lane at cutoff");radix++}
  }
  for(let p=3;p<=12;p++){
    const N=p*7-1,L=p-1,old=Array(N+1).fill(0n);old[1]=1n;old[2]=-2n;
    const b=expjet(old,N).map((x,n)=>n<=L?x:0n);
    const h=Array(N+1).fill(0n);h[p]=1n;
    const g=logjet(b,N).map((x,n)=>x+h[n]);
    const f=expjet(g,N),expected=product(b,expjet(h,N),N);
    for(let n=0;n<=N;n++){assert(f[n]===expected[n],"locked residue factor");lock++}
    for(let n=0;n<=L;n++){assert(g[n]===old[n],"prior log lock");lock++}
  }
  for(let A=16;A<=128;A+=4)for(let p=1;p<=24;p++){
    // Integer fixture of the clipped budget: D and C are integer-scaled by 18.
    const C=72,scale=18,Ds=Array.from({length:p},(_,a)=>(a*31+p*17+A)% (4*A+1));
    const minSum=Ds.reduce((s,d)=>s+Math.min(9*d,scale*A),0);
    const posSum=Ds.reduce((s,d)=>s+Math.max(0,scale*A-9*d-C),0);
    assert(minSum+posSum>=p*(scale*A-C),"clipped marginal");marginal++;
    const K=6*A,N=p*(K+1)-1;
    assert(N+1<=7*p*A,"common cutoff");marginal++;
    for(const d of Ds)if(d<=A){assert(40*(scale*A-9*d-C)>=9*scale*A,"slow lane scalar");marginal++}
  }
  assert(late>0,"late-return controls executed");return {recurrence,envelope,aliases,radix,jet,order,late,lock,marginal};
}
console.log(JSON.stringify(replay()));
