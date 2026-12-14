'use strict';
function replay(){
  const assert=(b,msg)=>{if(!b)throw Error(msg)};
  const binom=(n,k)=>{let b=1n;for(let i=1;i<=k;i++)b=b*BigInt(n-i+1)/BigInt(i);return b;};
  const expjet=(g,K)=>{
    const f=Array(K+1).fill(0n);f[0]=1n;
    for(let n=1;n<=K;n++)for(let k=1;k<=n;k++)
      f[n]+=binom(n-1,k-1)*(g[k]??0n)*f[n-k];
    return f;
  };
  const logjet=(f,K)=>{
    const g=Array(K+1).fill(0n);
    for(let n=1;n<=K;n++){
      g[n]=f[n];
      for(let k=1;k<n;k++)g[n]-=binom(n-1,k-1)*g[k]*f[n-k];
    }
    return g;
  };
  let logLock=0,jet=0,mask=0,box=0,collision=0,energy=0,good=0,weighted=0,quotient=0,radix=0,fixtures=0;
  for(let seed=1;seed<=140;seed++){
    const L=3+seed%8,p=L+1+seed%9,K=3*p+seed%12;
    const g=Array(K+1).fill(0n);g[1]=1n;
    for(let n=2;n<=L;n++)g[n]=BigInt((n*n+seed*n)%7-3);
    const old=expjet(g,K),T=old.map((x,n)=>n<=L?x:0n),h=logjet(T,K).map((x,n)=>x-g[n]);
    const C=Array(K+1).fill(0n);
    for(let n=p;n<=K;n+=p)C[n]=BigInt((n+seed)%7-3);
    const E=expjet(C,K),target=Array(K+1).fill(0n);
    for(let n=0;n<=K;n++)for(let a=0;a<=Math.min(n,L);a++)
      target[n]+=binom(n,a)*T[a]*E[n-a];
    const fresh=expjet(g.map((x,n)=>x+h[n]+C[n]),K);
    for(let n=0;n<=L;n++){assert(h[n]===0n&&fresh[n]===old[n],"old lock");logLock++}
    for(let n=0;n<=K;n++){
      assert(fresh[n]===target[n],"whole jet");jet++;
      if(n%p>L){assert(fresh[n]===0n,"masked coefficient");mask++}
    }
    const S=[];for(let n=0;n<=K;n++){
      if(fresh[n]!==0n)S.push(n);
      assert(S.length<=(L+1)*(Math.floor(n/p)+1),"box");box++;
    }
    fixtures++;
  }
  for(let seed=1;seed<=200;seed++){
    const L=seed%6,p=L+3+seed%17,d=12+seed%43,K=4*d+seed%17;
    const S=[],a=[];
    for(let n=0;n<=K;n++)if(n%p<=L&&(n+seed)%5!==0){S.push(n);a.push(BigInt((n*n+3*seed)%11-5||1))}
    const k=S.length,M=Math.floor(K/d),E=a.reduce((s,x)=>s+x*x,0n);
    let count=0,totalAbs=0n,totalPair=0n;
    for(let q=d;q<=2*d;q++){
      const bins=Array(q).fill(0n);for(let i=0;i<k;i++)bins[S[i]%q]+=a[i];
      const Eq=bins.reduce((s,x)=>s+x*x,0n);
      let alias=0n,abs=0n,collide=false;
      for(let i=0;i<k;i++)for(let j=i+1;j<k;j++)if((S[j]-S[i])%q===0){
        collide=true;const term=2n*a[i]*a[j];alias+=term;abs+=term<0n?-term:term;
      }
      assert(Eq-E===alias,"orthogonality");energy++;
      if(!collide){assert(Eq===E,"good modulus");good++}else count++;
      totalAbs+=(alias<0n?-alias:alias);totalPair+=abs;
    }
    assert(count<=M*k*(k-1)/2,"exception count");collision++;
    assert(totalAbs<=totalPair&&totalPair<=BigInt(M*k)*E,"weighted alias budget");weighted++;
    for(let n=0;n<=K;n++){const u=n%p,b=Math.floor(n/p);assert(u+p*b===n&&u<p,"radix");radix++;assert(b<=Math.floor(K/p),"quotient");quotient++}
    fixtures++;
  }
  return {fixtures,logLock,jet,mask,box,collision,energy,good,weighted,quotient,radix};
}
console.log(JSON.stringify(replay()));
