"use strict";
function replay() {
  "use strict";
  const abs=x=>x<0n?-x:x;
  function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a||1n}
  class Q {
    constructor(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}const g=gcd(a,b);this.a=a/g;this.b=b/g}
    add(x){return new Q(this.a*x.b+x.a*this.b,this.b*x.b)}
    sub(x){return new Q(this.a*x.b-x.a*this.b,this.b*x.b)}
    mul(x){return new Q(this.a*x.a,this.b*x.b)}
    div(x){return new Q(this.a*x.b,this.b*x.a)}
    pow(k){if(k<0)return new Q(this.b,this.a).pow(-k);return new Q(this.a**BigInt(k),this.b**BigInt(k))}
    le(x){return this.a*x.b<=x.a*this.b}
    eq(x){return this.a===x.a&&this.b===x.b}
    sq(){return this.mul(this)}
  }
  const q=x=>new Q(x), zero=q(0), one=q(1), sum=a=>a.reduce((s,x)=>s.add(x),zero), at=(a,i)=>a[i]??zero;
  const counts={};
  function check(ok,key){if(!ok)throw Error(key+" failed");counts[key]=(counts[key]??0)+1}
  function conv(a,b,N){return Array.from({length:N+1},(_,n)=>sum(Array.from({length:n+1},(_,j)=>at(a,j).mul(at(b,n-j)))))}
  function fixture(P,G,N) {
    const H=G.map((x,j)=>x.mul(q(j))), PH=conv(P,H,N);
    const e=[one];
    for(let n=1;n<=N;n++)e.push(sum(Array.from({length:n},(_,m)=>at(H,n-m).mul(e[m]))).div(q(n)));
    const a=conv(P,e,N);
    const kernel=(n,m,r)=>at(P,n-m).mul(q(n-2*m)).add(at(PH,n-m)).div(q(n).mul(P[0])).mul(r.pow(n-m));
    for(let n=1;n<=N;n++)check(a[n].eq(sum(Array.from({length:n},(_,m)=>kernel(n,m,one).mul(a[m])))),"exact differential recurrence");
    return {P,H,a,kernel,N};
  }
  function band(F,C,D,r,d0,base) {
    const {a,kernel,P,H}=F;
    const lo=[],hi=[];
    for(let n=0;n<=D;n++)if(a[n].a!==0n)(n<=C?lo:hi).push(n);
    if(!hi.length)return;
    const hinge=d=>base.pow(Math.max(0,d-d0));
    const weights=new Map(lo.map(n=>[n,one]));
    let prev=lo.at(-1),w=one;
    for(const n of hi){w=w.mul(hinge(n-prev));weights.set(n,w);prev=n}
    const b=n=>a[n].mul(r.pow(n)), y=n=>b(n).mul(weights.get(n));
    const E0=sum(lo.map(n=>b(n).sq()));
    let A=zero,B=zero,J=zero;
    for(const [i,n] of hi.entries()){
      const K=m=>kernel(n,m,r).mul(weights.get(n)).div(weights.get(m));
      const L=lo.map(m=>K(m)), T=hi.slice(0,i).map(m=>K(m));
      const u=sum(L.map((v,j)=>v.mul(b(lo[j]))));
      check(y(n).eq(u.add(sum(T.map((v,j)=>v.mul(y(hi[j])))))),"gauged signed recurrence");
      J=J.add(u.sq()); A=A.add(sum(L.map(x=>x.sq()))); B=B.add(sum(T.map(x=>x.sq())));
      for(const m of [...lo,...hi.slice(0,i)])check(weights.get(n).div(weights.get(m)).le(hinge(n-m)),"convex path gauge");
    }
    check(J.le(A.mul(E0)),"source Cauchy");
    const M=hi.length;
    const R=M===1?one:q(M).add(B).div(q(M-1)).pow(M-1);
    const total=sum(hi.map(n=>y(n).sq()));
    check(total.le(R.mul(J)),"determinant resolvent energy");
    for(let j=0;j<M;j++){
      const tail=sum(hi.slice(j).map(n=>b(n).sq())).mul(weights.get(hi[j]).sq());
      check(tail.le(total),"band gap charge");
      check(tail.le(R.mul(A).mul(E0)),"band injection budget");
    }
    if(P.slice(1).every(x=>x.a===0n)){
      const W=d=>at(H,d).mul(r.pow(d)).mul(hinge(d)).sq();
      let Ah=zero,Bh=zero;
      for(const n of hi){
        for(const m of lo)Ah=Ah.add(W(n-m).div(q(n).sq()));
        for(const m of hi)if(m<n)Bh=Bh.add(W(n-m).div(q(n).sq()));
      }
      check(A.le(Ah)&&B.le(Bh),"shift incidence envelopes");
      const g=hi[0]-lo.at(-1);
      const X=sum(H.map((_,d)=>d>=g?W(d).mul(q(Math.min(d,lo.length))):zero)).div(q(C+1).sq());
      check(Ah.le(X),"crossing gap incidence bound");
      const U=sum(H.map((_,d)=>W(d)));
      check(Bh.le(U.mul(sum(hi.map(n=>one.div(q(n).sq()))))),"internal inverse-square budget");
    }
  }
  const fixtures=[
    [[1],[0,1]],[[1],[0,0,0,2]],[[1],[0,1,-1,2]],[[1,2,-1],[0,1,-2]],[[2,-1,1],[0,-1,0,2]],[[1,0,3],[0,0,2]],
  ].map(([P,G])=>fixture(P.map(q),G.map(q),18));
  for(let p=2;p<=5;p++)fixtures.push(fixture([one],Array.from({length:p+1},(_,j)=>q(j===p?1:0)),18));
  for(let h=2;h<=9;h++){
    const G=Array.from({length:h+1},(_,j)=>j===0?zero:new Q(j%2?1:-1,j));
    const F=fixture([one],G,18);fixtures.push(F);
    for(let n=2;n<=h;n++)check(F.a[n].eq(zero),"locked blank window");
    check(F.a[h+1].sq().eq(new Q(1,(h+1)**2)),"first repair coefficient");
    const E=one.add(one), A=new Q(1,(h+1)**2);
    check(F.a[h+1].sq().div(E).eq(A.div(q(2))),"sharp one-row injection");
  }
  for(const F of fixtures)for(const r of [new Q(1,2),one,new Q(3,2)])for(const C of [0,1,3,6,10])for(const D of [Math.min(C+5,F.N),F.N])for(const [d0,base] of [[0,one],[1,q(2)],[4,new Q(3,2)]])band(F,C,D,r,d0,base);
  // Independent signed triangular matrices, including the zero-source perturbation.
  for(let m=1;m<=8;m++)for(let seed=0;seed<24;seed++){
    let x=[],u=[],B=zero;
    for(let i=0;i<m;i++){
      const z=new Q((i*11+seed*7)%9-4,3);u.push(z);
      let v=z;
      for(let j=0;j<i;j++){const t=new Q((i*13+j*7+seed*5)%11-5,4);B=B.add(t.sq());v=v.add(t.mul(x[j]))}
      x.push(v);
    }
    const R=m===1?one:q(m).add(B).div(q(m-1)).pow(m-1);
    check(sum(x.map(z=>z.sq())).le(R.mul(sum(u.map(z=>z.sq())))),"independent triangular fixture");
    let v=[];for(let i=0;i<m;i++){let z=zero;for(let j=0;j<i;j++)z=z.add(new Q((i*13+j*7+seed*5)%11-5,4).mul(v[j]));v.push(z)}
    check(v.every(z=>z.eq(zero)),"zero-source perturbation");
  }
  return {counts,total:Object.values(counts).reduce((a,b)=>a+b,0),fixtures:fixtures.length};
}
console.log(JSON.stringify(replay(), null, 2));
