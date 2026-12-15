"use strict";
function runChecks(){
  function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
  class Q{
    constructor(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}const g=gcd(a,b);this.a=a/g;this.b=b/g}
    add(y){return new Q(this.a*y.b+y.a*this.b,this.b*y.b)}
    neg(){return new Q(-this.a,this.b)}
    sub(y){return this.add(y.neg())}
    mul(y){return new Q(this.a*y.a,this.b*y.b)}
    div(y){return new Q(this.a*y.b,this.b*y.a)}
    pow(n){return new Q(this.a**BigInt(n),this.b**BigInt(n))}
    le(y){return this.a*y.b<=y.a*this.b}
    eq(y){return this.a===y.a&&this.b===y.b}
  }
  const q=(a,b=1)=>new Q(a,b),zero=q(0),one=q(1);
  const C=(a,b=zero)=>[a,b],O=C(zero),I=C(one),ii=C(zero,one);
  const add=(a,b)=>C(a[0].add(b[0]),a[1].add(b[1])),neg=a=>C(a[0].neg(),a[1].neg()),sub=(a,b)=>add(a,neg(b));
  const conj=a=>C(a[0],a[1].neg()),mul=(a,b)=>C(a[0].mul(b[0]).sub(a[1].mul(b[1])),a[0].mul(b[1]).add(a[1].mul(b[0])));
  const norm=a=>a[0].pow(2).add(a[1].pow(2)),scale=(a,s)=>C(a[0].mul(s),a[1].mul(s)),div=(a,b)=>scale(mul(a,conj(b)),one.div(norm(b)));
  const eq=(a,b)=>a[0].eq(b[0])&&a[1].eq(b[1]),sum=a=>a.reduce(add,O),pow=(a,n)=>{let r=I;for(let k=0;k<n;k++)r=mul(r,a);return r};
  const need=(x,m)=>{if(!x)throw Error(m)};
  const disk=[O,C(q(1,2)),C(q(-1,3)),C(zero,q(1,2)),C(q(1,4),q(1,3)),C(q(3,5),q(4,5)),I,neg(I)];
  const pts=disk.filter(x=>!norm(x).eq(one)), b=(a,z)=>div(sub(z,a),sub(I,mul(conj(a),z)));
  const lift=(c,z)=>div(add(c,z),add(I,mul(conj(c),z)));
  const down=(c,z)=>div(sub(z,c),sub(I,mul(conj(c),z)));
  const rec=(steps,z,tail=O)=>steps.reduceRight((v,[a,c])=>lift(c,mul(b(a,z),v)),tail);
  let stats={diskIdentity:0,automorphism:0,strip:0,lockedNode:0,lockedJet:0,gram:0,gramCS:0,projection:0,mask:0,negative:0};
  for(const c of disk)for(const z of disk){
    need(norm(add(I,mul(conj(c),z))).sub(norm(add(c,z))).eq(one.sub(norm(c)).mul(one.sub(norm(z)))),"disk defect");stats.diskIdentity++;
    if(!norm(z).eq(one)){need(norm(lift(c,z)).le(one),"disk self-map");stats.automorphism++;
      if(!norm(c).eq(one)){need(eq(down(c,lift(c,z)),z),"inverse strip");stats.strip++}
      else need(eq(lift(c,z),c),"saturation");
    }
  }
  // Exact series through degree N.
  const N=4, fill=()=>Array.from({length:N+1},()=>O), con=a=>{let x=fill();x[0]=a;return x};
  const Z=fill();Z[1]=I;
  const sadd=(a,b)=>a.map((v,k)=>add(v,b[k])),smul=(a,b)=>a.map((_,k)=>sum(Array.from({length:k+1},(_,j)=>mul(a[j],b[k-j]))));
  const sdiv=(a,b)=>{let out=[];for(let k=0;k<=N;k++)out.push(div(sub(a[k],sum(Array.from({length:k},(_,j)=>mul(out[j],b[k-j])))),b[0]));return out};
  const sneg=a=>a.map(neg);
  const sb=a=>sdiv(sadd(Z,con(neg(a))),sadd(con(I),sneg(smul(con(conj(a)),Z))));
  const srec=(steps,tail=O)=>steps.reduceRight((v,[a,c])=>{let z=smul(sb(a),v);return sdiv(sadd(con(c),z),sadd(con(I),smul(con(conj(c)),z)))},con(tail));
  for(let p=1;p<=4;p++)for(let i=0;i<disk.length;i++)for(let j=0;j<pts.length;j++){
    const a=pts[j],d=pts[(j+1)%pts.length],steps=Array.from({length:p},(_,k)=>[O,k===0?O:disk[(i+k)%disk.length]]);
    steps.push([a,disk[i]],[d,disk[(i+2)%disk.length]]);
    const tail=ii;
    for(const w of [a,d]){need(eq(rec(steps,w,tail),rec(steps,w)),"locked node");stats.lockedNode++}
    const s=srec(steps,tail),t=srec(steps);
    for(let k=0;k<p;k++){need(eq(s[k],t[k]),"locked jet");stats.lockedJet++}
  }
  for(let seed=0;seed<48;seed++){
    const nodes=[pts[(seed+1)%pts.length],pts[(seed+3)%pts.length],pts[(seed+4)%pts.length]];
    const degrees=Array.from({length:7},(_,i)=>i+1).filter(i=>(seed>>((i-1)%5))&1);
    const U=nodes.map((z,i)=>degrees.map(m=>m>i?pow(z,m):O));
    const coeff=degrees.map((m,i)=>disk[(i+seed)%disk.length]);
    const y=U.map(row=>sum(row.map((a,j)=>mul(a,coeff[j]))));
    const K=U.map(row=>U.map(col=>sum(row.map((v,j)=>mul(v,conj(col[j]))))));
    for(let i=0;i<3;i++)for(let j=0;j<3;j++){need(eq(K[i][j],conj(K[j][i])),"Hermitian");stats.gram++}
    for(let k=0;k<disk.length;k++){
      const x=[disk[k],disk[(k+1)%disk.length],disk[(k+2)%disk.length]];
      const xx=sum(x.map((v,i)=>mul(conj(v),sum(K[i].map((a,j)=>mul(a,x[j]))))));
      const us=degrees.map((m,j)=>sum(x.map((v,i)=>mul(conj(U[i][j]),v))));
      const en=us.reduce((s,a)=>s.add(norm(a)),zero);
      need(eq(xx,C(en)),"exact gram square");stats.gram++;
      const E=coeff.reduce((s,a)=>s.add(norm(a)),zero);
      need(norm(sum(x.map((v,i)=>mul(conj(v),y[i])))).le(E.mul(en)),"Gram CS");stats.gramCS++;
    }
  }
  for(let a=0;a<=8;a++)for(let c=0;c<=8;c++)for(let L=0;L<=Math.min(a,c);L++){
    const x=C(q(a,8),q(a-c,7)),y=C(q(c,8),q(c-a,6));
    need(q(4).mul(q(L,8).pow(2)).le(norm(add(x,y))),"positive projection");stats.projection++;
  }
  // Strict gap for the worked finite-window obstruction; no floating point.
  const U=q(12000), CR=q(1,60).add(q(1,3840)), CA=q(1,16711680);
  need(U.mul(CR).le(q(29,2).pow(2)),"mass upper bound");stats.mask++;
  let e3=zero,fac=1n,pow3=1n;for(let k=0;k<=7;k++){if(k){fac*=BigInt(k);pow3*=3n}e3=e3.add(q(pow3,fac))}
  need(q(39,2).le(e3),"e^3 lower");stats.mask++;
  need(q(4).mul(U).mul(CA).le(q(1,81))&&!q(1,81).le(q(4).mul(U).mul(CA)),"even repair strict exclusion");stats.mask++;
  need(q(4080).le(U),"marginal budget admits fixture");stats.mask++;
  // Non-aligned first moment: exact disk for g1=i, A=1, w=1/2.
  // h0 disk center i/5 radius 1/5; G disk center 2i/5 radius 2/5.
  const hcenter=C(zero,q(1,5)),rad=q(1,5),den=norm(add(I,hcenter)).sub(rad.pow(2));
  const gc=scale(sub(add(hcenter,C(norm(hcenter))),C(rad.pow(2))),q(2).div(den));
  const gr=q(2).mul(rad).div(den);
  need(eq(gc,C(zero,q(2,5)))&&gr.eq(q(2,5))&&q(-2,3).le(q(-2,5)),"strict marginal improvement");stats.negative++;
  return stats;
}
console.log("PASS",JSON.stringify(runChecks()));
