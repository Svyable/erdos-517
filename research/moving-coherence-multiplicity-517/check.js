function check(){
  const abs=x=>x<0n?-x:x;
  const gcd=(a,b)=>b?gcd(b,a%b):abs(a);
  const frac=(a,b=1n)=>{if(b===0n)throw Error("zero");if(b<0n){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g]};
  const add=(a,b)=>frac(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
  const sub=(a,b)=>add(a,[-b[0],b[1]]);
  const mul=(a,b)=>frac(a[0]*b[0],a[1]*b[1]);
  const div=(a,b)=>frac(a[0]*b[1],a[1]*b[0]);
  const le=(a,b)=>a[0]*b[1]<=b[0]*a[1];
  const fa=a=>[abs(a[0]),a[1]];
  const one=frac(1n),two=frac(2n);
  let counts={fixtures:0,jetRows:0,correlations:0,bandwidth:0,coherence:0,lowEnergy:0};
  function req(x,label){if(!x)throw Error(label)}
  for(let m=1;m<=5;m++)for(let b=0;b<=3;b++)for(let c=0;c<=2;c++)for(const N of [3,7,15,31]){
    const M=BigInt(m),B=BigInt(b),C=BigInt(c),n=BigInt(N),len=n+1n;
    const s=(n+1n)**2n, a=s-1n, base=12n*s,Q=base**(2n*n);
    const delta=add(frac(2n*n,s),frac(B+C,M*2n**n));
    if(!le(delta,frac(3n,4n)))continue;
    counts.fixtures++;
    let p=[1n];
    for(const [k,l] of [[m,12n],[b,4n],[c,-3n]])for(let j=0;j<k;j++){
      let pp=Array(p.length+1).fill(0n);
      p.forEach((v,i)=>{pp[i]+=v;pp[i+1]-=l*v});p=pp;
    }
    const raw=Array.from({length:2*N+1},(_,j)=>j===0?0n:-(M*12n**BigInt(j)+B*4n**BigInt(j)+C*(-3n)**BigInt(j)));
    for(let j=1;j<=2*N;j++){
      let v=0n;for(let i=1;i<=j;i++)v+=raw[i]*(p[j-i]||0n);
      req(v===BigInt(j)*(p[j]||0n),"log derivative lock");counts.jetRows++;
    }
    const h=raw.map((v,j)=>v*a**BigInt(j)*base**BigInt(2*N-j));
    let E=0n,peak=0n,J=0n;
    for(let j=N;j<=2*N;j++){E+=h[j]**2n;if(h[j]**2n>peak)peak=h[j]**2n}
    for(let j=1;j<N;j++)J+=h[j]**2n;
    const beta=div(mul(two,add(mul(two,delta),mul(delta,delta))),mul(sub(one,delta),sub(one,delta)));
    let D=frac(0n),H=frac(0n);
    for(let l=1;l<=N;l++){
      let k=0n;for(let j=N;j<=2*N-l;j++)k+=h[j+l]*h[j];
      const ideal=frac(len-BigInt(l),len);
      req(le(fa(sub(frac(k,E),ideal)),beta),"normalized autocorrelation");counts.correlations++;
      D=add(D,frac(-h[l]*k,Q*E*BigInt(l)));H=add(H,frac(1n,BigInt(l)));
    }
    const idealD=mul(frac(M),sub(H,frac(n,len)));
    const err=add(add(mul(mul(frac(M),beta),H),frac(M*n,s)),frac(B+C));
    req(le(fa(sub(D,idealD)),err),"coherence error");counts.coherence++;
    const lowerW=mul(frac(len),div(mul(sub(one,delta),sub(one,delta)),mul(add(one,delta),add(one,delta))));
    req(le(lowerW,frac(E,peak)),"effective bandwidth");counts.bandwidth++;
    const upperJ=add(frac(2n*M*M*n),frac(2n*(B+C)**2n,3n));
    req(le(frac(J,Q*Q),upperJ),"low-mode energy");counts.lowEnergy++;
  }
  return counts;
}
console.log(JSON.stringify(check()));
