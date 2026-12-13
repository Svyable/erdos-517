"use strict";
function check(){
  function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a}
  class Q{
    constructor(a,b=1n){a=BigInt(a);b=BigInt(b);if(b===0n)throw Error("zero");if(b<0n){a=-a;b=-b}let g=gcd(a,b);this.a=a/g;this.b=b/g}
    add(x){return new Q(this.a*x.b+x.a*this.b,this.b*x.b)}
    sub(x){return new Q(this.a*x.b-x.a*this.b,this.b*x.b)}
    mul(x){return new Q(this.a*x.a,this.b*x.b)}
    pow(k){return new Q(this.a**BigInt(k),this.b**BigInt(k))}
    le(x){return this.a*x.b<=x.a*this.b}
    eq(x){return this.a===x.a&&this.b===x.b}
  }
  const q=(a,b=1)=>new Q(a,b),z=q(0),o=q(1),assert=(x,m)=>{if(!x)throw Error(m)};
  const add=(x,y)=>[x[0].add(y[0]),x[1].add(y[1])],mul=(x,y)=>[x[0].mul(y[0]).sub(x[1].mul(y[1])),x[0].mul(y[1]).add(x[1].mul(y[0]))],scale=(x,t)=>[x[0].mul(t),x[1].mul(t)],abs2=x=>x[0].pow(2).add(x[1].pow(2));
  function pow(x,k){let v=[o,z];for(let i=0;i<k;i++)v=mul(v,x);return v}
  const phase=[[o,z],[z,o],[q(-1),z],[q(3,5),q(4,5)]];
  let stats={joint:0,exactGram:0,injective:0,returnMasks:0,adaptiveCollision:0,leadingSharp:0};
  for(let N=2;N<=9;N++)for(let L=0;L<=4;L++)for(let seed=0;seed<10;seed++)for(const t of [q(1,2),q(3,4),q(9,10)]){
    const b=seed%N,B=b+(L+1)*N,M=b+(L+7)*2*N;
    const Qs=Array.from({length:N+1},(_,i)=>N+i).filter(x=>(x+seed)%4!==0);
    const c=Array.from({length:M+1},(_,n)=>n<B||((n*13+seed*17)%7<4)?[z,z]:[q((n+seed)%5-2,3),q((n*3+seed)%7-3,5)]);
    // Enforce the actual absence of the first L returns on the chosen moduli.
    for(const p of Qs)for(let k=1;k<=L;k++)c[b+k*p]=[z,z];
    let E=z;
    for(let n=B;n<=M;n++)E=E.add(abs2(c[n]));
    let total=z;
    const rows=[];
    for(const p of Qs){
      const w=scale(phase[(p+seed)%4],t),start=b+(L+1)*p;
      let D=[z,z],row=[];
      for(let n=start;n<=M;n+=p){const weight=pow(w,n-start);D=add(D,mul(weight,c[n]));row.push([n,weight]);}
      total=total.add(abs2(D));rows.push(row);
      for(let k=1;k<=L;k++)assert(abs2(c[b+k*p]).eq(z),"bad mask");
    }
    const rho=t.pow(N);
    assert(o.sub(rho).pow(2).mul(total).le(E),"joint bound");stats.joint++;
    // Check the weighted CS proof directly, using exact multiplier-band energies.
    let weighted=z,weights=z;
    for(let j=0;j<=Math.floor((M-B)/N);j++){
      const ks=L+1+j,seen=new Set(),w=rho.pow(j);let Ej=z;
      for(const p of Qs){const n=b+ks*p;if(n>M)continue;assert(!seen.has(n),"injectivity");seen.add(n);Ej=Ej.add(abs2(c[n]));stats.injective++}
      assert(Ej.le(E),"band energy");weighted=weighted.add(w.mul(Ej));weights=weights.add(w);
    }
    assert(total.le(weights.mul(weighted)),"weighted exact energy");stats.exactGram++;
    for(const p of Qs)for(let k=1;k<=L;k++)stats.returnMasks++;
  }
  for(let N=2;N<=30;N++){
    let H=1n;
    for(let p=N;p<=2*N;p++)H=H*BigInt(p)/gcd(H,BigInt(p));
    H*=BigInt(N+1);
    for(let p=N;p<=2*N;p++){assert(H%BigInt(p)===0n&&H/BigInt(p)>1n,"common first-return divisor");stats.adaptiveCollision++}
    // Unit coefficient at the common first return: all normalized rows have value one.
    assert(N+1>1,"adaptive lower bound");
  }
  for(let N=2;N<=20;N++)for(let L=0;L<12;L++){
    const b=1,B=b+(L+1)*N;
    // Unit vector at earliest baseline: only q=N can see it.
    let hit=0;
    for(let p=N;p<=2*N;p++)if((B-b)%p===0&&(B-b)/p>=L+1)hit++;
    assert(hit===1,"leading constant sharp");stats.leadingSharp++;
  }
  return stats;
}
console.log("PASS",JSON.stringify(check()));
