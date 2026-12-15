"use strict";
function check() {
  const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
  function q(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("division by zero");if(b<0n){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g]}
  const zero=q(0),one=q(1),add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>q(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],abs=a=>q(a[0]<0n?-a[0]:a[0],a[1]),lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
  const coeff=(p,i)=>p[i]||zero,trim=p=>{while(p.length&&eq(p[p.length-1],zero))p.pop();return p};
  function pmul(a,b){let c=Array(a.length+b.length-1).fill(zero);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=add(c[i+j],mul(a[i],b[j]));return trim(c)}
  function rem(a,b){let c=trim(a.slice());while(c.length>=b.length){let i=c.length-b.length,k=div(c[c.length-1],b[b.length-1]);for(let j=0;j<b.length;j++)c[i+j]=sub(c[i+j],mul(k,b[j]));trim(c)}return c}
  function factor(roots){let p=[one];for(const r of roots)p=pmul(p,[q(-r),one]);return p}
  const shift=(p,k)=>Array(k).fill(zero).concat(p);
  const same=(a,b)=>{for(let i=0;i<Math.max(a.length,b.length);i++)if(!eq(coeff(a,i),coeff(b,i)))return false;return true};
  function assert(b){if(!b)throw Error("certificate failure")}
  function solve(mat){let a=mat.map(x=>x.slice()),n=a.length;for(let i=0;i<n;i++){let p=i;while(p<n&&eq(a[p][i],zero))p++;assert(p<n);[a[i],a[p]]=[a[p],a[i]];let t=a[i][i];a[i]=a[i].map(x=>div(x,t));for(let j=0;j<n;j++)if(j!==i){t=a[j][i];a[j]=a[j].map((x,k)=>sub(x,mul(t,a[i][k])))}}return a.map(r=>r[n])}
  function correction(old,T,K,target){let d=T.length-1,v=shift(old,K),cols=Array.from({length:d},(_,j)=>rem(shift(v,j),T)),rhs=rem(target,T),mat=Array.from({length:d},(_,i)=>cols.map(c=>coeff(c,i)).concat([coeff(rhs,i)]));return pmul(v,solve(mat))}
  function expJet(g,M){let a=[one];for(let n=1;n<=M;n++){let s=zero;for(let k=1;k<=n;k++)s=add(s,mul(mul(q(k),coeff(g,k)),a[n-k]));a.push(div(s,q(n)))}return a}
  let fixtures=0,jetLocks=0,oldChecks=0,newChecks=0,decay=0;
  for(const oldRoots of [[1],[-1,1],[1,1,-1]])for(const newRoots of [[3],[3,3],[3,4],[3,3,4]])for(const target of [[one],[q(2),q(-3),q(1)]]) {
    const old=factor(oldRoots),T=factor(newRoots);
    let prev=null;
    for(const K of [12,24,48,96]){
      const h=correction(old,T,K,target);
      assert(rem(h,old).length===0);oldChecks++;
      assert(same(rem(h,T),rem(target,T)));newChecks++;
      assert(h.slice(0,K).every(x=>eq(x,zero)));
      let g=[zero,one,q(1,2)],gnew=Array.from({length:Math.max(g.length,h.length)},(_,i)=>add(coeff(g,i),coeff(h,i)));
      assert(same(expJet(g,Math.min(K-1,10)),expJet(gnew,Math.min(K-1,10))));jetLocks++;
      let mass=h.reduce((s,x)=>add(s,abs(x)),zero);
      if(prev!==null){assert(lt(mass,prev));decay++}prev=mass;
      if(K===96)assert(lt(mass,q(1,1000000)));
      fixtures++;
    }
  }
  return {fixtures,oldChecks,newChecks,jetLocks,decay};
}
console.log("PASS", JSON.stringify(check()));
