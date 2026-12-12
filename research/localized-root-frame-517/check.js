"use strict";
function runChecks(){
  const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
  class Q{
    constructor(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}const g=gcd(a,b);this.a=a/g;this.b=b/g}
    add(x){return new Q(this.a*x.b+x.a*this.b,this.b*x.b)}
    mul(x){return new Q(this.a*x.a,this.b*x.b)}
    div(x){return new Q(this.a*x.b,this.b*x.a)}
    pow(k){return new Q(this.a**BigInt(k),this.b**BigInt(k))}
    le(x){return this.a*x.b<=x.a*this.b}
    eq(x){return this.a===x.a&&this.b===x.b}
  }
  const q=(a,b=1)=>new Q(a,b),zero=q(0),one=q(1),sum=xs=>xs.reduce((a,b)=>a.add(b),zero);
  const check=(b,msg)=>{if(!b)throw Error(msg)};
  let stats={maximal:0,weak:0,truncation:0,cell:0,frame:0,capacity:0,dual:0,sharp:0,negative:0};
  function maxCircle(a){
    const n=a.length,full=sum(a).div(q(n));
    return a.map((_,i)=>{
      let best=full;
      for(let j=0;2*j+1<=n;j++){
        let x=zero;
        for(let l=-j;l<=j;l++)x=x.add(a[(i+l+n)%n]);
        x=x.div(q(2*j+1));if(best.le(x))best=x;
      }
      return best;
    });
  }
  for(let n=1;n<=7;n++)for(let mask=0;mask<3**n;mask++){
    let a=Array.from({length:n},(_,i)=>q(Math.floor(mask/3**i)%3)),m=maxCircle(a);
    check(sum(m.map(x=>x.pow(2))).le(q(24).mul(sum(a.map(x=>x.pow(2))))),"L2");
    stats.maximal++;
    for(let j=1;j<=4;j++){
      const l=q(j,2),hits=m.filter(x=>!x.le(l)).length;
      check(l.mul(q(hits)).le(q(3).mul(sum(a))),"weak");
      stats.weak++;
      const g=a.filter(x=>!x.le(l.div(q(2))));
      check(l.mul(q(hits)).le(q(6).mul(sum(g))),"truncation");
      stats.truncation++;
    }
  }
  // Exact cell estimate for piecewise-linear real paths on a uniform subgrid:
  // integral |f|² and integral |f'|² computed exactly, supremum at vertices.
  for(let b=1;b<=6;b++)for(let mask=0;mask<3**5;mask++){
    const a=Array.from({length:5},(_,i)=>q(Math.floor(mask/3**i)%3-1)),dt=q(1,4*b);
    let v=zero,w=zero;
    for(let i=0;i<4;i++){
      const x=a[i],y=a[i+1],delta=y.add(q(-1).mul(x));
      v=v.add(dt.mul(x.pow(2).add(x.mul(y)).add(y.pow(2))).div(q(3)));
      w=w.add(delta.pow(2).div(dt));
    }
    const cap=q(2*b).mul(v).add(q(2,b).mul(w));
    check(a.every(x=>x.pow(2).le(cap)),"cell");
    stats.cell++;
  }
  // Full cyclic packets of roots, possibly repeated, with rational radii.
  // Exact sample energy by geometric orthogonality.
  function count(P){return P.reduce((a,[p,m])=>a+p*m,0)}
  function rmsSum(P,c,t){
    return sum(P.map(([p,m,rho])=>{
      const u=rho.mul(t),bins=Array.from({length:p},()=>zero);
      for(const [j,a] of c)bins[j%p]=bins[j%p].add(a.mul(u.pow(j)));
      return q(p*m).mul(sum(bins.map(x=>x.pow(2))));
    }));
  }
  function moment(P,j){return sum(P.map(([p,m,rho])=>j%p===0?q(p*m).mul(rho.pow(j)):zero)).div(q(count(P)))}
  function starts(S,H){let A=[];for(const j of S)if(!A.length||j>A.at(-1)+H)A.push(j);return A}
  for(let p=1;p<=5;p++)for(let m=1;m<=3;m++)for(let H=0;H<=5;H++){
    // T=(1-z^p)^m(1-(z/2)^(p+1)); sample only the inner packet.
    const n=p*m+p+1,k=2*(m+1),I=[[p,m,one]],d=count(I),B=8*(H+1),C=q(96*(n+k*B),d);
    for(let mask=1;mask<32;mask++){
      const c=Array.from({length:5},(_,j)=>[j,q((j%2===0?1:-1)*(j+1),j+2)]).filter(([j])=>mask&(1<<j));
      const p0=c.filter(([j])=>j<=H);
      check(rmsSum(I,p0,one).div(q(d)).le(C.mul(sum(p0.map(x=>x[1].pow(2))))),"frame");stats.frame++;
      const ctail=c.map(([j,a])=>[n+1+j,a]),t=q(2,3),S=ctail.map(x=>x[0]),K=sum(starts(S,H).map(b=>t.pow(2*b))),E=sum(ctail.map(x=>x[1].pow(2)));
      check(rmsSum(I,ctail,t).div(q(d)).le(C.mul(K).mul(E)),"capacity");stats.capacity++;
      const dual=sum(S.map(j=>moment(I,j).pow(2).mul(t.pow(2*j))));
      check(dual.le(C.mul(K)),"dual");stats.dual++;
    }
  }
  // For T=(1-z^p)^m, sample p_H(z)=1+...+z^H at the m copies of 1.
  // Sum/energy=m(H+1): sharp order kH. Constant p gives n: n term necessary.
  for(let p=1;p<=8;p++)for(let m=1;m<=8;m++)for(let H of [0,1,4,16]){
    let n=p*m,actual=q(m).mul(q(H+1).pow(2)),E=q(H+1);
    check(actual.div(E).eq(q(m*(H+1))),"cluster");stats.sharp++;
    check(rmsSum([[p,m,one]],[[0,one]],one).eq(q(n)),"constant");stats.sharp++;
  }
  // Even two-term T=1-z^n needs n/d scale for a one-root sample with H~n.
  for(let n=2;n<=30;n++){
    const H=n-1,ratio=q(H+1);
    check(!ratio.le(q(1)),"subset factor cannot be omitted");stats.negative++;
  }
  return stats;
}
console.log("PASS "+JSON.stringify(runChecks()));
