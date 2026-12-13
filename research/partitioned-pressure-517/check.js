"use strict";
function runChecks(){
  const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
  class Q{
    constructor(a,b=1n){a=BigInt(a);b=BigInt(b);if(b===0n)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);this.a=a/g;this.b=b/g}
    add(x){return new Q(this.a*x.b+x.a*this.b,this.b*x.b)}
    sub(x){return this.add(x.neg())}
    neg(){return new Q(-this.a,this.b)}
    mul(x){return new Q(this.a*x.a,this.b*x.b)}
    div(x){return new Q(this.a*x.b,this.b*x.a)}
    pow(k){k=BigInt(k);if(k<0n)return new Q(this.b,this.a).pow(-k);return new Q(this.a**k,this.b**k)}
    eq(x){return this.a===x.a&&this.b===x.b}
    le(x){return this.a*x.b<=x.a*this.b}
    abs(){return this.a<0n?this.neg():this}
  }
  const q=(a,b=1)=>new Q(a,b),zero=q(0),one=q(1),two=q(2),sum=xs=>xs.reduce((a,b)=>a.add(b),zero);
  const need=(ok,label)=>{if(!ok)throw Error(label)};
  let stats={gibbsAMGM:0,partitionedBudget:0,strictPartition:0,bandKernel:0,bandCS:0,tailKernel:0,varianceTrim:0,binomialJet:0,lockedWindow:0,varianceSharp:0};
  for(let a=1;a<=4;a++)for(let b=1;b<=4;b++)for(let c=1;c<=3;c++)
  for(let i=1;i<=4;i++)for(let j=1;j<=4;j++){
    const A=[a,b,c],v=[q(i,3),q(j,4),q(3,2)],S=a+b+c;
    const X=sum(A.map((a,k)=>q(a).mul(v[k])));
    const prod=v.reduce((p,x,k)=>p.mul(x.pow(A[k])),one);
    need(prod.le(X.div(q(S)).pow(S)),"weighted Gibbs tangent");stats.gibbsAMGM++;
    const t=[q(i,3).pow(a+b),q(j,4).pow(a+b),q(3,2)];
    const group=q(a+b).mul(q(i,3).pow(a)).mul(q(j,4).pow(b)).add(q(c).mul(t[2]));
    const total=sum(A.map((a,k)=>q(a).mul(t[k])));
    need(group.le(total),"disjoint partition budget");stats.partitionedBudget++;
  }
  for(let a=1;a<=6;a++)for(let b=a+1;b<=8;b++){
    const v1=q(1,a+1),v2=q(1,b+1),g=v1.mul(v2),am=v1.add(v2).div(two).pow(2);
    need(g.le(am)&&!g.eq(am),"strict partition");stats.strictPartition++;
  }
  const points=[q(1,2),q(-1,3),q(2,3),q(-1,2)];
  const moment=(xs,ws,ells,k)=>sum(xs.map((x,i)=>k>ells[i]?ws[i].mul(x.pow(k)):zero));
  for(const a of points)for(const b of points)for(const c of points)for(let e=1;e<=3;e++)for(let f=1;f<=3;f++){
    const xs=[a,b,c],ws=[q(1,6),q(1,3),q(1,2)],ells=[e,f,2];
    for(const [lo,hi] of [[1,4],[3,6],[5,8]]){
      let direct=zero,E=zero,dot=zero;
      for(let k=lo;k<=hi;k++){const m=moment(xs,ws,ells,k),g=q((-1)**k,k+1);direct=direct.add(m.pow(2));E=E.add(g.pow(2));dot=dot.add(g.mul(m))}
      let pair=zero;
      for(let i=0;i<3;i++)for(let j=0;j<3;j++){
        const start=Math.max(lo,ells[i]+1,ells[j]+1),v=xs[i].mul(xs[j]);
        if(start<=hi)pair=pair.add(ws[i].mul(ws[j]).mul(v.pow(start)).mul(one.sub(v.pow(hi-start+1))).div(one.sub(v)))
      }
      need(pair.eq(direct),"band kernel");stats.bandKernel++;
      need(dot.pow(2).le(E.mul(direct)),"band Cauchy");stats.bandCS++;
    }
    const K=6,t=xs.reduce((m,x)=>m.le(x.abs())?x.abs():m,zero);
    let tail=zero;
    for(let i=0;i<3;i++)for(let j=0;j<3;j++){
      const v=xs[i].mul(xs[j]),start=Math.max(K+1,ells[i]+1,ells[j]+1);
      tail=tail.add(ws[i].mul(ws[j]).mul(v.pow(start)).div(one.sub(v)))
    }
    let first=zero;for(let k=K+1;k<=K+4;k++)first=first.add(moment(xs,ws,ells,k).pow(2));
    need(first.le(tail)&&tail.le(t.pow(2*(K+1)).div(one.sub(t.pow(2)))),"infinite geometric tail");stats.tailKernel++;
  }
  for(let mask=0;mask<81;mask++){
    let m=mask;const x=Array.from({length:4},()=>{let t=m%3;m=Math.floor(m/3);return q(t-1)});
    const mu=sum(x).div(q(x.length)),V=sum(x.map(a=>a.sub(mu).pow(2))).div(q(x.length));
    for(let B=1;B<16;B++){
      const xs=x.filter((_,i)=>B&(1<<i)),p=q(xs.length,x.length),l=sum(xs).div(q(xs.length));
      need(p.mul(mu.sub(l).pow(2)).le(one.sub(p).mul(V)),"trim variance");stats.varianceTrim++;
    }
  }
  function logJet(A,N){let g=[zero];for(let m=1;m<=N;m++){let v=q(m).mul(A[m]||zero);for(let k=1;k<m;k++)v=v.sub(q(k).mul(g[k]).mul(A[m-k]||zero));g.push(v.div(q(m)))}return g}
  function expJet(g,N){let A=[one];for(let m=1;m<=N;m++){let v=zero;for(let k=1;k<=m;k++)v=v.add(q(k).mul(g[k]||zero).mul(A[m-k]));A.push(v.div(q(m)))}return A}
  function fold(map,k,v,d){const a=Math.floor(k/d),b=k-a*d;const w=(a%2===0?v:v.neg());map[b]=map[b].add(w)}
  for(let p=1;p<=3;p++)for(let h=2;h<=8;h++){
    const d=p*h,n=d+p,N=n+8;
    let T=Array.from({length:N+1},()=>zero);T[0]=one;T[d]=one;T[p]=q(-1).div(two.pow(p));T[n]=T[p];
    const g=logJet(T,N),A=expJet(g,N),expected=Array.from({length:n+1},()=>zero);expected[d]=one;
    for(let k=1;k<=h+1;k++)expected[p*k]=expected[p*k].sub(two.pow(-p*k).div(q(k)));
    need(expected.every((v,k)=>v.eq(g[k])),"actual logarithm formula");stats.binomialJet++;
    need(A.every((v,k)=>v.eq(T[k])),"locked entire window");stats.lockedWindow++;
    let re=Array.from({length:d},()=>zero);
    for(let k=1;k<=n;k++){fold(re,k,g[k].div(two),d);fold(re,-k,g[k].div(two),d)}
    const inner=re[0];let sq=Array.from({length:d},()=>zero);
    for(let i=0;i<d;i++)for(let j=0;j<d;j++)fold(sq,i+j,re[i].mul(re[j]),d);
    const vi=sq[0].sub(inner.pow(2));
    const innerFormula=q(-1).add(two.pow(-d).div(q(h)));
    need(inner.eq(innerFormula)&&zero.le(vi),"inner cyclic mean");
    const outer=sum(g.slice(0,n+1).map((v,k)=>v.mul(two.pow(k))));
    const harmonic=sum(Array.from({length:h+1},(_,i)=>one.div(q(i+1))));
    need(outer.eq(two.pow(d).sub(harmonic)),"outer cyclic mean");
    const e=q(p,n),r=one.sub(e),loss=e.mul(outer.sub(inner)),V=r.mul(vi).add(e.mul(r).mul(outer.sub(inner).pow(2)));
    need(r.mul(loss.pow(2)).le(e.mul(V)),"sharp trim bound");
    if(h>=6)need(q(99,100).pow(2).mul(e).mul(V).le(r.mul(loss.pow(2))),"asymptotic sharpness");
    stats.varianceSharp++;
  }
  return stats;
}
console.log("PASS", JSON.stringify(runChecks()));
