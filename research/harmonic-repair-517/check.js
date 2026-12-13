"use strict";
function runChecks(){
  function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a}
  class Q{constructor(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("denom");if(b<0n){a=-a;b=-b}const g=gcd(a,b);this.a=a/g;this.b=b/g}
    add(x){return new Q(this.a*x.b+x.a*this.b,this.b*x.b)} sub(x){return this.add(new Q(-x.a,x.b))} mul(x){return new Q(this.a*x.a,this.b*x.b)} div(x){return new Q(this.a*x.b,this.b*x.a)} pow(k){return new Q(this.a**BigInt(k),this.b**BigInt(k))} le(x){return this.a*x.b<=x.a*this.b} eq(x){return this.a===x.a&&this.b===x.b}}
  const q=(a,b=1)=>new Q(a,b),zero=q(0),one=q(1),two=q(2),check=(ok,msg)=>{if(!ok)throw Error(msg)},sum=xs=>xs.reduce((s,x)=>s.add(x),zero);
  const c=(a,b=zero)=>[a,b],co=c(one),cz=c(zero),add=(a,b)=>c(a[0].add(b[0]),a[1].add(b[1])),sub=(a,b)=>c(a[0].sub(b[0]),a[1].sub(b[1])),mul=(a,b)=>c(a[0].mul(b[0]).sub(a[1].mul(b[1])),a[0].mul(b[1]).add(a[1].mul(b[0]))),conj=a=>c(a[0],zero.sub(a[1])),scale=(a,s)=>c(a[0].mul(s),a[1].mul(s)),abs2=a=>a[0].pow(2).add(a[1].pow(2));
  function pow(a,n){let r=co;for(let j=0;j<n;j++)r=mul(r,a);return r}
  const units=[co,c(q(-1)),c(zero,one),c(zero,q(-1)),c(q(3,5),q(4,5)),c(q(-5,13),q(12,13))];
  let stats={filterIdentity:0,poissonSandwich:0,logFloor:0,sharpPackets:0,lockedJet:0,sharpLimitFormula:0,monotoneBudget:0};
  function fixture(points,weights,w,t,p){
    const A=sum(weights),t2=t.pow(2),tau=t.pow(p);let I=zero,H=zero,J=zero;
    for(let a=0;a<points.length;a++){
      const z=mul(w,conj(points[a]));check(abs2(z).eq(t2),"radius");let P=cz;
      for(let k=0;k<p;k++)P=add(P,pow(z,k));
      I=I.add(weights[a].mul(one.sub(t2)).mul(abs2(P)));
      H=H.add(weights[a].mul(one.sub(t2)).div(abs2(sub(co,z))));
      for(let m=1;m<p;m++)J=J.sub(two.mul(weights[a]).mul(pow(z,m)[0]).mul(one.sub(t2.pow(p-m))));
    }
    check(I.eq(one.sub(tau.pow(2)).mul(A).sub(J)),"filtered moment identity");stats.filterIdentity++;
    check(one.sub(tau).pow(2).mul(H).le(I)&&I.le(one.add(tau).pow(2).mul(H)),"Poisson sandwich");stats.poissonSandwich++;
    const L=A.sub(H),low=J.div(one.sub(tau).pow(2)).sub(two.mul(tau).mul(A).div(one.sub(tau))),up=J.div(one.add(tau).pow(2)).add(two.mul(tau).mul(A).div(one.add(tau)));
    check(low.le(L)&&L.le(up),"log floor/ceiling");stats.logFloor++;return {J,low,L};
  }
  for(let seed=0;seed<24;seed++){const weights=units.map((_,j)=>q((seed*(j+3)+j*j+7)%13,1+(seed+j)%5));for(const t of [q(1,5),q(1,2),q(4,5),q(19,20)])for(const u of units)for(const p of [1,2,3,5,8])fixture(units,weights,scale(u,t),t,p)}
  for(const points of [[co],[co,c(q(-1))],[co,c(q(-1)),c(zero,one),c(zero,q(-1))]]){const p=points.length;for(const t of [q(0),q(1,10),q(1,2),q(3,4),q(9,10),q(99,100)]){const f=fixture(points,points.map(()=>q(1,p)),c(t),t,p);check(f.J.eq(zero)&&f.low.eq(f.L),"sharp packet");stats.sharpPackets++}}
  function expJet(g,N){let a=[one];for(let m=1;m<=N;m++){let v=zero;for(let k=1;k<=m;k++)v=v.add(q(k).mul(g[k]||zero).mul(a[m-k]));a.push(v.div(q(m)))}return a}
  for(let n=1;n<=7;n++)for(let h=2;h<=5;h++){const p=n*h,N=p-1,g=Array.from({length:p+1},()=>zero);for(let k=1;k<h;k++)g[n*k]=q(-1,k);g[p]=q(-17,13);const a=expJet(g,N);check(a.every((x,i)=>x.eq(i===0?one:i===n?q(-1):zero)),"locked sparse jet");stats.lockedJet++}
  for(const t of [q(1,5),q(1,2),q(9,10)])for(let p=2;p<=10;p++){const tau=t.pow(p),lim=two.mul(tau).div(one.sub(tau));let old=zero;for(const v of [q(1,2),q(3,4),q(9,10),q(99,100),q(999,1000)]){const ratio=one.add(v).mul(tau).div(one.sub(v.mul(tau)));check(old.le(ratio)&&ratio.le(lim),"sharp ratio");old=ratio;stats.sharpLimitFormula++}const v=q(999,1000);const err=tau.mul(one.sub(v)).mul(one.add(tau)).div(one.sub(tau).mul(one.sub(v.mul(tau))));check(lim.sub(old).eq(err),"sharp ratio error")}
  for(let C=1;C<=5;C++)for(let D=0;D<=5;D++)for(let k=1;k<=6;k++)for(let x=0;x<10;x++){const f=x=>q(x*x).mul(q(C+D*x).pow(k));check(f(x).le(f(x+1)),"monotone budget");stats.monotoneBudget++}
  return stats;
}
console.log("PASS",JSON.stringify(runChecks()));
