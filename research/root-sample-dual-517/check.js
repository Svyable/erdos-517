// Exact rational tests for root-sample block capacity. No complex floating arithmetic.
"use strict";
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a}
class Q {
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
const q=(a,b=1)=>new Q(a,b), zero=q(0),one=q(1);
const sum=xs=>xs.reduce((s,x)=>s.add(x),zero);
const need=(x,msg)=>{if(!x)throw Error(msg)};
function starts(S,h){let out=[];for(const m of S)if(!out.length||m>out.at(-1)+h)out.push(m);return out}
function cap(S,h,t){return sum(starts(S,h).map(b=>t.pow(2*b)))}
function energy(c){return sum(c.map(([m,a])=>a.pow(2)))}
function count(P){return P.reduce((n,[p,r])=>n+p,0)}
// A packet consists of all p-th roots of unity multiplied by rho.
// Orthogonality gives squared sample norm exactly via residue classes.
function rms2(c,P,t){
  return sum(P.map(([p,rho])=>{
    const u=t.mul(rho), rows=Array.from({length:p},()=>zero);
    for(const [m,a] of c)rows[m%p]=rows[m%p].add(a.mul(u.pow(m)));
    return q(p).mul(sum(rows.map(z=>z.pow(2))));
  })).div(q(count(P)))
}
function mu(m,P){return sum(P.map(([p,rho])=>m%p===0?q(p).mul(rho.pow(m)):zero)).div(q(count(P)))}
function mean(c,P,t){return sum(c.map(([m,a])=>a.mul(t.pow(m)).mul(mu(m,P))))}
function momentBudget(S,P,t){return sum(S.map(m=>mu(m,P).pow(2).mul(t.pow(2*m))))}
let stats={block:0,subset:0,mean:0,geometric:0,sharp:0,locked:0,negative:0,jet:0};
for(let h=0;h<=4;h++)for(const t of [q(1,2),q(2,3),q(3,4)]){
  const P=[[h+1,one],[h+3,q(2,3)]],I=[P[1]],n=count(P),d=count(I);
  for(let j=1;j<=h;j++)need(mu(j,P).eq(zero),"moment cancellation");
  for(let mask=1;mask<64;mask++){
    const c=[];for(let i=0;i<6;i++)if(mask&(1<<i))c.push([5+i,q(i%2===0?i+1:-(i+1),i+2)]);
    const S=c.map(x=>x[0]),K=cap(S,h,t),E=energy(c),J=S[0];
    need(rms2(c,P,t).le(K.mul(E)),"full frame");stats.block++;
    need(rms2(c,I,t).le(q(n,d).mul(K).mul(E)),"subset frame");stats.subset++;
    const B=momentBudget(S,I,t);
    need(mean(c,I,t).pow(2).le(B.mul(E))&&B.le(q(n,d).mul(K)),"dual moment budget");stats.mean++;
    need(K.mul(one.sub(t.pow(2*(h+1)))).le(t.pow(2*J)),"geometric capacity");stats.geometric++;
  }
}
for(let p=2;p<=8;p++)for(const t of [q(1,2),q(2,3),q(3,4)]){
  const P=[[p,one]],S=[2*p,3*p,4*p],c=S.map(m=>[m,t.pow(m)]);
  const K=cap(S,p-1,t),E=energy(c);
  need(rms2(c,P,t).eq(K.mul(E)),"sharp frame");
  need(mean(c,P,t).pow(2).eq(momentBudget(S,P,t).mul(E)),"sharp mean");
  stats.sharp++;
}
// Omitting the cancellation hypothesis fails even with a single block.
need(!rms2([[0,one],[1,one]],[[1,one]],q(3,4)).le(q(2)),"hypothesis deletion");
stats.negative++;
// Coefficient recurrence for exp(-sum_{j=1}^K w^j/j).
for(let K=1;K<=60;K++){
  const a=[one];for(let m=1;m<=K+1;m++){
    let v=zero;for(let j=1;j<=Math.min(m,K);j++)v=v.sub(a[m-j]);
    a.push(v.div(q(m)));
  }
  need(a[1].eq(q(-1))&&a.slice(2,K+1).every(x=>x.eq(zero))&&a[K+1].eq(q(1,K+1)),"locked jet");stats.locked++;
}
// Recover log coefficients from exact products of cyclic-packet factors.
function product(A,B){let C=Array.from({length:A.length+B.length-1},()=>zero);for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++)C[i+j]=C[i+j].add(A[i].mul(B[j]));return C}
function packetPoly(p,rho){let A=Array.from({length:p+1},()=>zero);A[0]=one;A[p]=one.div(rho.pow(p)).neg();return A}
function logJet(A,N){let g=[zero];for(let m=1;m<=N;m++){let s=q(m).mul(A[m]||zero);for(let k=1;k<m;k++)s=s.sub(q(k).mul(g[k]).mul(A[m-k]||zero));g.push(s.div(q(m)))}return g}
for(let p=2;p<=7;p++)for(let s=2;s<=7;s++){
  const T=product(packetPoly(p,one),packetPoly(s,q(2,3))),N=T.length-1,
    P=packetPoly(3,q(1,2)),gt=logJet(T,N),gp=logJet(P,N);
  for(let m=1;m<=N;m++){
    let pm=(m%3===0?q(3).div(q(1,2).pow(m)):zero),
      tm=(m%p===0?q(p):zero).add(m%s===0?q(s).div(q(2,3).pow(m)):zero);
    need(gt[m].sub(gp[m]).eq(pm.sub(tm).div(q(m))),"exact finite-zero correction");stats.jet++;
  }
}
console.log("PASS "+JSON.stringify(stats));
