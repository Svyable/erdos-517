"use strict";
function check(){
  function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a}
  class Q{
    constructor(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}const g=gcd(a,b);this.a=a/g;this.b=b/g}
    add(x){return new Q(this.a*x.b+x.a*this.b,this.b*x.b)}
    neg(){return new Q(-this.a,this.b)}
    sub(x){return this.add(x.neg())}
    mul(x){return new Q(this.a*x.a,this.b*x.b)}
    div(x){return new Q(this.a*x.b,this.b*x.a)}
    pow(j){return new Q(this.a**BigInt(j),this.b**BigInt(j))}
    le(x){return this.a*x.b<=x.a*this.b}
    lt(x){return this.a*x.b<x.a*this.b}
    eq(x){return this.a===x.a&&this.b===x.b}
  }
  const q=(a,b=1)=>new Q(a,b),z=q(0),one=q(1),two=q(2),four=q(4);
  const sum=xs=>xs.reduce((s,x)=>s.add(x),z);
  const need=(ok,msg)=>{if(!ok)throw Error(msg)};
  function psd(A){
    A=A.map(row=>row.slice());
    for(let i=0;i<A.length;i++){
      const a=A[i][i];if(a.lt(z))return false;
      if(a.eq(z)){for(let j=i+1;j<A.length;j++)if(!A[i][j].eq(z))return false;continue}
      for(let j=i+1;j<A.length;j++)for(let k=i+1;k<A.length;k++)A[j][k]=A[j][k].sub(A[j][i].mul(A[i][k]).div(a));
    }
    return true;
  }
  const stats={moments:0,upperFrames:0,traceFrames:0,radialFrames:0,exactTransport:0,monomialSharp:0,outerRadiusWall:0,negative:0,powerDefect:0};
  // Balanced cyclic packets: a r^p=b s^p. Rotated packet has opposite pth moment.
  for(let p=1;p<=5;p++)for(const r of [one,q(3,4)])for(const s of [q(1,2),q(2,3),q(7,8)]){
    const ratio=s.pow(p).div(r.pow(p)),a=ratio.a,b=ratio.b,N=a+b,h=2*p-1;
    function gram(j,k,aa,bb){
      const t=j-k;if(t%p!==0)return z;
      const sign=Math.abs(t/p)%2?-1n:1n;
      return q(aa,N).mul(r.pow(j+k)).add(q(sign*bb,N).mul(s.pow(j+k)));
    }
    for(let j=1;j<=h;j++){need(gram(j,0,a,b).eq(z),"moment");stats.moments++}
    for(const [aa,bb] of [[a,b],[a,b/2n],[a/2n,b],[0n,b],[a,0n]]){
      if(aa+bb===0n)continue;
      const tau=q(aa+bb,N),rho=aa===0n?s:bb===0n?r:(r.le(s)?r:s);
      const masks=[1,(1<<(h+1))-1,1|(1<<p),1|(1<<h)];
      for(let seed=1;seed<=8;seed++)masks.push((seed*57+13)&((1<<(h+1))-1));
      for(const mask of masks){
        const J=Array.from({length:h+1},(_,i)=>i).filter(i=>mask&(1<<i));if(!J.length)continue;
        const G=J.map(j=>J.map(k=>gram(j,k,aa,bb))),I=J.map((j,i)=>J.map((k,l)=>q(i===l?1:0)));
        need(psd(G.map((row,i)=>row.map((x,k)=>I[i][k].sub(x))))&&psd(G),"upper contraction");stats.upperFrames++;
        const traceL=one.sub(sum(J.map((j,i)=>one.sub(G[i][i]))));
        const radialL=one.sub(q(J.length).mul(one.sub(tau))).sub(q(Math.max(...J)).mul(one.sub(rho.pow(2))));
        for(const [L,key] of [[traceL,"traceFrames"],[radialL,"radialFrames"]]){
          need(psd(G.map((row,i)=>row.map((x,k)=>x.sub(I[i][k].mul(L))))),"lower frame "+key);stats[key]++;
        }
      }
    }
  }
  function sqrtTriangle(X,Y,Z){const t=X.sub(Y).sub(Z);return t.le(z)||t.pow(2).le(four.mul(Y).mul(Z))}
  for(let p=1;p<=6;p++)for(const v of [q(99,100),q(999,1000),q(19,20)])for(const w of [q(98,100),q(997,1000),q(97,100)])for(const mult of [3,5,9,20]){
    const n=2*p,b=p*mult,u=v.pow(p),t=w.pow(p).neg();
    const Bv=v.pow(n).sub(one).div(u.pow(mult)),Bw=w.pow(n).sub(one).div(t.pow(mult));
    const c=Bv.sub(Bw).div(u.sub(t)),a=Bv.sub(c.mul(u));
    need(!a.eq(z)&&!c.eq(z),"supported repair exponents");
    need(one.sub(v.pow(n)).add(a.mul(u.pow(mult))).add(c.mul(u.pow(mult+1))).eq(z),"plus root");
    need(one.sub(w.pow(n)).add(a.mul(t.pow(mult))).add(c.mul(t.pow(mult+1))).eq(z),"minus root");
    const r0=v.le(w)?v:w,X=a.pow(2).add(c.pow(2)).mul(r0.pow(2*b));
    const inner=a.pow(2).mul(r0.pow(2*b)).add(c.pow(2).mul(r0.pow(2*(b+p))));
    const DJ=one.sub(v.pow(p)).pow(2).add(one.sub(w.pow(p)).pow(2)).div(two);
    const DS=one.sub(v.pow(n)).pow(2).add(one.sub(w.pow(n)).pow(2)).div(two);
    need(DJ.lt(one)&&inner.le(X),"usable geometry");need(sqrtTriangle(X,DJ.mul(X),DS),"transport inequality");stats.exactTransport++;
  }
  for(let n=2;n<=12;n++)for(const v of [q(99,100),q(9,10),q(1,2)])for(const mult of [2,5,20]){
    const b=n*mult,c=v.pow(n).sub(one).div(v.pow(b));
    need(one.sub(v.pow(n)).add(c.mul(v.pow(b))).eq(z),"exact root packet");
    const D=one.sub(v.pow(n)).pow(2);
    need(c.pow(2).mul(v.pow(2*b)).eq(D),"sharp inner transport");stats.monomialSharp++;
    need(D.lt(c.pow(2)),"outer energy exceeds inner sharp bound");stats.outerRadiusWall++;
  }
  const v=q(99,100),n=4,c0=v.pow(n).sub(one).div(v.pow(8)),c1=v.pow(n).sub(one).div(v.pow(400));
  need(c0.pow(2).mul(q(100)).lt(c1.pow(2)),"start-degree-free outer bound fails");stats.negative++;
  for(const u of [z,q(1,100),q(1,2),q(99,100),one])for(let k=0;k<=50;k++){need(one.sub(u.pow(k)).le(q(k).mul(one.sub(u))),"power deficit");stats.powerDefect++}
  return stats;
}
console.log("PASS",JSON.stringify(check()));
