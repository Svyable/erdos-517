'use strict';
// Exact arithmetic regression; not a continuum or Lean certificate.
function check(){
  const ok=(b,msg)=>{if(!b)throw Error(msg)};
  const gcd=(a,b)=>{while(b){const t=a%b;a=b;b=t}return a<0n?-a:a};
  const add=([a,b],[c,d])=>{const n=a*d+c*b,m=b*d,g=gcd(n,m);return [n/g,m/g]};
  const le=([a,b],[c,d])=>a*d<=c*b;
  const abs=x=>x<0n?-x:x;
  const sq=x=>x*x;
  const radii=[[1,5],[1,3],[1,2],[2,3],[3,4],[9,10],[1,1],[10,9],[4,3],[3,2],[2,1],[3,1],[5,1]];
  const count={fixtures:0,flow:0,derivative:0,pointwise:0,maximal:0,tail:0,sharp:0};
  function fixture(coeff){
    const N=coeff.length-1, S=coeff.map((a,n)=>a? n:-1).filter(n=>n>=0);
    if(!S.length)return;
    const Q=[]; for(let q=Math.floor(N/2)+1;q<=N;q++){const pairs=S.filter(i=>i+q<=N&&coeff[i+q]).map(i=>[i,i+q]);if(pairs.length)Q.push({q,pairs,max:[0n,1n]});}
    for(const [a0,b0] of radii){
      const a=BigInt(a0),b=BigInt(b0);
      const v=coeff.map((c,n)=>BigInt(Math.abs(c))*a**BigInt(n)*b**BigInt(N-n));
      const E=v.reduce((s,x)=>s+sq(x),0n), M=v.reduce((s,x,n)=>s+BigInt(n)*sq(x),0n);
      const H=v.reduce((s,x,n)=>2*n>N?s+sq(x):s,0n);
      const HM=v.reduce((s,x,n)=>2*n>N?s+BigInt(n)*sq(x):s,0n);
      const current=2n*(HM*E-H*M);
      let pairCurrent=0n;
      for(const i of S)for(const j of S)if(2*i<=N&&2*j>N)pairCurrent+=2n*BigInt(j-i)*sq(v[i])*sq(v[j]);
      ok(current===pairCurrent&&current>=0n,"cross-cut identity");count.flow++;
      let total=[0n,1n];
      for(const row of Q){
        const {q,pairs}=row,c=BigInt(pairs.length);
        const A=2n*pairs.reduce((s,[i,j])=>s+v[i]*v[j],0n);
        const Ad=2n*pairs.reduce((s,[i,j])=>s+(BigInt(i+j)*E-2n*M)*v[i]*v[j],0n);
        ok(abs(Ad)<=2n*BigInt(N)*A*E,"log slope");count.derivative++;
        const energy=pairs.reduce((s,[i,j])=>s+sq(v[i])*sq(v[j]),0n);
        ok(sq(A)<=4n*c*energy&&A<=E,"Cauchy/matching");count.pointwise++;
        total=add(total,[BigInt(q)*sq(A),c*sq(E)]);
        const w=[sq(A),sq(E)];if(le(row.max,w))row.max=w;
      }
      ok(le(total,[2n*current,sq(E)]),"weighted flow");
    }
    let total=[0n,1n];for(const {q,pairs,max} of Q)total=add(total,[BigInt(q)*max[0],BigInt(pairs.length)*max[1]]);
    ok(le(total,[4n*BigInt(N),1n]),"sampled maximal bound");count.maximal++;count.fixtures++;
  }
  for(let N=1;N<=8;N++)for(let mask=1;mask<2**(N+1);mask++)fixture(Array.from({length:N+1},(_,n)=>(mask>>n)&1));
  let seed=1234567;const rng=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
  for(let t=0;t<90;t++){const N=9+rng()%24;fixture(Array.from({length:N+1},()=>rng()%3?0:1+rng()%7));}
  for(let t=0;t<70;t++){
    const N=2+rng()%14,D=N+1+rng()%40;
    const c=Array.from({length:D+1},(_,n)=>n===0||n===D?1:rng()%4?0:1+rng()%9);
    const E0=c.slice(0,N+1).reduce((s,x)=>s+sq(BigInt(x)),0n),Et=c.slice(N+1).reduce((s,x)=>s+sq(BigInt(x)),0n);
    for(const [a0,b0] of [[1,2],[2,3],[3,4],[9,10]]){
      const a=BigInt(a0),b=BigInt(b0);
      const v=c.map((x,n)=>BigInt(x)*a**BigInt(n)*b**BigInt(D-n));
      const E=v.slice(0,N+1).reduce((s,x)=>s+sq(x),0n);
      for(let q=Math.floor(N/2)+1;q<=N;q++){
        const lanes=Array(q).fill(0n);for(let n=N+1;n<=D;n++)lanes[n%q]+=v[n];
        const A=lanes.reduce((s,x)=>s+sq(x),0n),bq=b**BigInt(2*q),aq=a**BigInt(2*q);
        ok(A*E0*(bq-aq)<=E*Et*bq,"retreated tail bound");count.tail++;
      }
    }
  }
  for(let s=2;s<=20;s++){const d=4*s,N=d+s-1;for(let q=d;q<=d+Math.floor(s/2);q++){const c=Array.from({length:N+1},(_,i)=>i<s||i>=d?1:0);const pairs=c.reduce((t,x,i)=>t+(x&&i+q<=N&&c[i+q]?1:0),0);ok(2*pairs>=s,"sharp block");count.sharp++;}}
  return count;
}
console.log(JSON.stringify(check()));
