"use strict";
function runChecks(){
  function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a}
  class Q{
    constructor(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}const g=gcd(a,b);this.a=a/g;this.b=b/g}
    add(x){return new Q(this.a*x.b+x.a*this.b,this.b*x.b)}
    neg(){return new Q(-this.a,this.b)}
    sub(x){return this.add(x.neg())}
    mul(x){return new Q(this.a*x.a,this.b*x.b)}
    div(x){return new Q(this.a*x.b,this.b*x.a)}
    pow(k){return new Q(this.a**BigInt(k),this.b**BigInt(k))}
    le(x){return this.a*x.b<=x.a*this.b}
    eq(x){return this.a===x.a&&this.b===x.b}
  }
  const q=(a,b=1)=>new Q(a,b),z=q(0),one=q(1),two=q(2),need=(ok,msg)=>{if(!ok)throw Error(msg)};
  const sum=xs=>xs.reduce((s,x)=>s.add(x),z);
  const c=(a,b=z)=>[a,b],cz=c(z),co=c(one);
  const add=(a,b)=>c(a[0].add(b[0]),a[1].add(b[1]));
  const sub=(a,b)=>c(a[0].sub(b[0]),a[1].sub(b[1]));
  const mul=(a,b)=>c(a[0].mul(b[0]).sub(a[1].mul(b[1])),a[0].mul(b[1]).add(a[1].mul(b[0])));
  const conj=a=>c(a[0],a[1].neg());
  const scale=(a,s)=>c(a[0].mul(s),a[1].mul(s));
  const abs2=a=>a[0].pow(2).add(a[1].pow(2));
  const div=(a,b)=>scale(mul(a,conj(b)),one.div(abs2(b)));
  function pow(a,n){let r=co;for(let i=0;i<n;i++)r=mul(r,a);return r}
  const ceq=(a,b)=>a[0].eq(b[0])&&a[1].eq(b[1]);
  let stats={pairKernel:0,collisionError:0,nearPacket:0,negative:0,gcdBudget:0,sharpGcd:0,lockedJet:0,fraction:0};
  const pts=[co,c(q(-1)),c(z,one),c(z,q(-1)),c(q(3,5),q(4,5)),c(q(1,2)),c(q(2,3),q(1,3))];
  for(const a of pts)for(const b of pts)for(const u of [q(1,2),q(9,10),q(99,100),q(999,1000)])for(const L of [1,3,7]){
    const v=mul(a,conj(b)),zz=scale(v,u),s=one.sub(u),K=div(pow(zz,L),sub(co,zz)),res=scale(K,s);
    const tail=div(pow(zz,L+5),sub(co,zz));
    let partial=cz;for(let j=L;j<L+5;j++)partial=add(partial,pow(zz,j));
    need(ceq(K,add(partial,tail)),"exact geometric kernel");stats.pairKernel++;
    if(ceq(v,co)){need(ceq(res,c(u.pow(L))),"collision mass");stats.collisionError++}
    else for(const eta of [q(1,8),q(1,4),q(1,2),one]){
      if(eta.pow(2).le(abs2(sub(co,v)))&&two.mul(s).le(eta)){
        need(abs2(res).le(two.mul(s).div(eta).pow(2)),"separated error");stats.collisionError++;
      }
    }
  }
  function packetK(a,b,r,p,li,lj){
    const v=a.mul(b).div(r.pow(2)),m=p*(Math.floor(Math.max(li,lj)/p)+1);
    return v.pow(m).div(one.sub(v.pow(p)));
  }
  for(const p of [2,3,4,5])for(const L of [10,40,120]){
    const r=one.add(q(1,100000*L)),a=one,b=one.sub(q(1,10000000000n*BigInt(L)));
    const x=p,y=p+L*p;
    const kii=packetK(a,a,r,p,x,x),kjj=packetK(b,b,r,p,y,y),kij=packetK(a,b,r,p,x,y);
    need(!a.eq(b)&&q(0).le(kij)&&q(99,100).pow(2).mul(kii).mul(kjj).le(kij.pow(2)),"near disjoint packet covariance");
    need(kij.pow(2).le(kii.mul(kjj)),"Cauchy bound");stats.nearPacket++;
  }
  // Uniform decay by absolute cutoff difference alone fails for disjoint packet radii.
  const a=one,b=one.sub(q(1,1000000000000n)),r=one.add(q(1,10000000));
  need(q(9,10).pow(2).mul(packetK(a,a,r,2,2,2)).mul(packetK(b,b,r,2,202,202)).le(packetK(a,b,r,2,2,202).pow(2)),"absolute-gap deletion");
  stats.negative++;
  function trim(A){while(A.length&&A.at(-1).eq(z))A.pop();return A}
  function rem(A,B){
    A=trim(A.slice());B=trim(B.slice());need(B.length>0,"zero divisor");
    while(A.length>=B.length){const d=A.length-B.length,v=A.at(-1).div(B.at(-1));for(let j=0;j<B.length;j++)A[d+j]=A[d+j].sub(v.mul(B[j]));trim(A)}
    return A;
  }
  function gcdPoly(A,B){A=trim(A.slice());B=trim(B.slice());while(B.length){[A,B]=[B,rem(A,B)]}return A}
  function product(A,B){let C=Array.from({length:A.length+B.length-1},()=>z);for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++)C[i+j]=C[i+j].add(A[i].mul(B[j]));return trim(C)}
  function pad(A,n){return Array.from({length:n+1},(_,i)=>A[i]||z)}
  for(let mask=0;mask<256;mask++){
    const T=[one,...Array.from({length:8},(_,i)=>mask&(1<<i)?q((i%2?1:-1)*(i+1)):z),one];
    const n=T.length-1;
    for(let gap=1;gap<=5;gap++){
      let U=pad(T,n+gap);U[n+gap]=q(1,3);if(gap>1)U[n+1]=q(mask%3-1);
      const d=gcdPoly(T,U).length-1;need(d<=gap-1,"nested gcd budget");stats.gcdBudget++;
      if(gap===1)need(d===0,"adjacent no common root");
    }
  }
  for(let d=1;d<=12;d++)for(let n=d;n<=d+6;n++){
    const A=pad([one],d);A[d]=q(-1);
    const B=pad([one],n-d);B[n-d]=B[n-d].add(one);
    const T=product(A,B),m=n+d+1,U=pad(T,m);
    U[n+1]=q(3);U[m]=q(-3);
    need(gcdPoly(T,U).length-1===d,"sharp multiplicity degree");stats.sharpGcd++;
  }
  function logJet(A,N){const g=[z];for(let m=1;m<=N;m++){let v=q(m).mul(A[m]||z);for(let k=1;k<m;k++)v=v.sub(q(k).mul(g[k]).mul(A[m-k]||z));g.push(v.div(q(m)))}return g}
  function expJet(g,N){const a=[one];for(let m=1;m<=N;m++){let v=z;for(let k=1;k<=m;k++)v=v.add(q(k).mul(g[k]||z).mul(a[m-k]));a.push(v.div(q(m)))}return a}
  for(let n=2;n<=9;n++)for(let gap=1;gap<=4;gap++){
    let T=pad([one],n+2*gap);T[n]=q(-1);T[n+gap]=q(1,100);T[n+2*gap]=q(1,10000);
    const N=T.length+6,jet=expJet(logJet(T,N),N);
    need(jet.every((a,i)=>a.eq(T[i]||z)),"exact locked sparse jet");stats.lockedJet++;
  }
  for(let d=1;d<=40;d++)for(let M=2;M<=15;M++)for(let q0=1;q0<=15;q0++){
    const n=M*d+M-1;if(n<=q0*d)need(M<q0,"positive fraction reciprocal bound");stats.fraction++;
  }
  return stats;
}
console.log("PASS", JSON.stringify(runChecks()));
