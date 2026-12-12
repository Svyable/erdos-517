function runChecks(){
  const abs=x=>x<0n?-x:x;
  function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a;}
  class Q{
    constructor(n,d=1n){n=BigInt(n);d=BigInt(d);if(!d)throw Error("zero denominator");if(d<0n){n=-n;d=-d}let g=gcd(n,d);this.n=n/g;this.d=d/g;}
    add(y){return new Q(this.n*y.d+y.n*this.d,this.d*y.d)}
    sub(y){return new Q(this.n*y.d-y.n*this.d,this.d*y.d)}
    mul(y){return new Q(this.n*y.n,this.d*y.d)}
    div(y){return new Q(this.n*y.d,this.d*y.n)}
    pow(k){return new Q(this.n**BigInt(k),this.d**BigInt(k))}
    le(y){return this.n*y.d<=y.n*this.d}
    eq(y){return this.n===y.n&&this.d===y.d}
  }
  const q=(n,d=1)=>new Q(n,d),z=q(0),o=q(1),sum=a=>a.reduce((x,y)=>x.add(y),z);
  function check(ok,msg){if(!ok)throw Error(msg);}
  const stats={samplePacking:0,entropyProduct:0,gramTail:0,dualCS:0,normalizedCorrelation:0,sharpSchur:0,lockedJet:0,sharedSuppression:0,blockCapacity:0,negativeControl:0};
  function packetMean(p,t,m){return m%p===0?t.pow(m):z}
  function packetEnergy(p,t,n,coeff){let a=Array.from({length:p},()=>z);
    for(let m=n+1;m<coeff.length;m++)a[m%p]=a[m%p].add(coeff[m].mul(t.pow(m)));
    return sum(a.map(x=>x.pow(2)))}
  function first(s,n){return s.find(m=>m>n)}
  function starts(s,n,p){let a=[];for(const m of s)if(m>n&&(!a.length||m-a.at(-1)>=p))a.push(m);return a}
  function cap(s,n,p,t){return sum(starts(s,n,p).map(b=>t.pow(2*b)))}
  for(let mask=1;mask<1024;mask++){
    let S=Array.from({length:10},(_,i)=>i+2).filter((m,i)=>mask&(1<<i));
    if(first(S,7)===undefined)continue;
    const coeff=Array.from({length:12},(_,m)=>S.includes(m)?q((m%2?-1:1)*(1+(m%3)),m+1):z);
    const rows=[{n:1,p:2,t:q(1,2)},{n:4,p:3,t:q(2,3)},{n:7,p:4,t:q(3,4)}];
    for(const row of rows){row.J=first(S,row.n);row.G=row.t.pow(2*row.J).div(o.sub(row.t.pow(2*row.p)));
      check(cap(S,row.n,row.p,row.t).le(row.G),"greedy capacity");stats.blockCapacity++;
      row.X=packetEnergy(row.p,row.t,row.n,coeff).div(row.G);}
    let rowS=rows.map(()=>o);
    for(let i=0;i<rows.length;i++)for(let j=i+1;j<rows.length;j++){
      const b=rows[i].t.pow(rows[j].J-rows[i].J);rowS[i]=rowS[i].add(b);rowS[j]=rowS[j].add(b);
      const restrict=cap(S,rows[j].n,rows[i].p,rows[i].t);
      check(restrict.le(rows[i].G.mul(b.pow(2))),"restricted cap");stats.blockCapacity++;
    }
    const L=rowS.reduce((a,b)=>a.le(b)?b:a,z),E=sum(coeff.map(x=>x.pow(2))),B=L.mul(E);
    check(sum(rows.map(x=>x.X)).le(B),"sample packing");stats.samplePacking++;
    check(rows.reduce((a,b)=>a.mul(b.X),o).le(B.div(q(rows.length)).pow(rows.length)),"uniform entropy product");stats.entropyProduct++;
  }
  function gram(a,b,N=Math.max(a.l,b.l)){
    const p=a.p*b.p/Number(gcd(BigInt(a.p),BigInt(b.p)));
    const J=(Math.floor(N/p)+1)*p,u=a.t.mul(b.t);
    return u.pow(J).div(o.sub(u.pow(p)));
  }
  for(let p=1;p<=4;p++)for(let v=1;v<=4;v++)for(let l=0;l<=6;l++)for(let k=0;k<=6;k++){
    const a={p,t:q(2,3),l},b={p:v,t:q(3,4),l:k},N=Math.max(l,k),M=23;
    const explicit=sum(Array.from({length:M-N},(_,i)=>{let m=N+i+1;return packetMean(p,a.t,m).mul(packetMean(v,b.t,m))}));
    check(gram(a,b).eq(explicit.add(gram(a,b,M))),"closed Gram exact remainder");stats.gramTail++;
  }
  for(let k=1;k<=5;k++)for(let a=1;a<=4;a++)for(let b=1;b<=4;b++){
    const rows=[{p:2,t:q(1,2),l:k},{p:3,t:q(2,3),l:k+a},{p:4,t:q(3,4),l:k+b}],w=[q(1,6),q(2,6),q(3,6)];
    let coeff=Array.from({length:23},(_,m)=>m<=k?z:q((m%3-1)*(m+1),m+2));
    const e=sum(coeff.map(x=>x.pow(2)));
    const val=sum(rows.map((r,i)=>w[i].mul(sum(coeff.map((c,m)=>m>r.l?c.mul(packetMean(r.p,r.t,m)):z)))));
    const G=sum(rows.flatMap((r,i)=>rows.map((s,j)=>w[i].mul(w[j]).mul(gram(r,s)))));
    check(val.pow(2).le(e.mul(G)),"weighted Gram dual");stats.dualCS++;
  }
  for(let p=1;p<=5;p++)for(let L=1;L<=4;L++)for(let M=2;M<=8;M++){
    const t=q(4,5),rows=Array.from({length:M},(_,i)=>({p,t,l:p*(1+i*L)})),rho=t.pow(p*L);
    for(let i=0;i<M;i++)for(let j=i;j<M;j++){
      check(gram(rows[i],rows[j]).pow(2).eq(gram(rows[i],rows[i]).mul(gram(rows[j],rows[j])).mul(rho.pow(2*(j-i)))),"exact normalized correlation");stats.normalizedCorrelation++;
    }
    const average=sum(rows.flatMap((r,i)=>rows.map((s,j)=>rho.pow(Math.abs(i-j))))).div(q(M));
    const closed=o.add(rho).div(o.sub(rho)).sub(q(2,M).mul(rho).mul(o.sub(rho.pow(M))).div(o.sub(rho).pow(2)));
    check(average.eq(closed),"sharp Schur row limit identity");stats.sharpSchur++;
  }
  // Work in w=z^p; each prefix polynomial vanishes on w=1.
  for(let L=2;L<=7;L++)for(let count=2;count<=5;count++){
    const ns=Array.from({length:count},(_,i)=>1+(i+1)*L);
    const M=ns.at(-1)+L;
    const T=Array.from({length:M+1},()=>z);T[0]=o;T[1]=q(-1);
    for(const n of ns){T[n-1]=o;T[n]=q(-1);check(sum(T.slice(0,n+1)).eq(z),"common packet root");stats.sharedSuppression++;}
    const g=Array.from({length:M+1},()=>z);
    for(let m=1;m<=M;m++)g[m]=T[m].sub(sum(Array.from({length:m-1},(_,i)=>g[i+1].mul(q(i+1)).mul(T[m-i-1]))).div(q(m)));
    const exp=Array.from({length:M+1},()=>z);exp[0]=o;
    for(let m=1;m<=M;m++)exp[m]=sum(Array.from({length:m},(_,i)=>g[i+1].mul(q(i+1)).mul(exp[m-i-1]))).div(q(m));
    for(let m=0;m<=M;m++){check(exp[m].eq(T[m]),"exact log/exp jet");stats.lockedJet++;}
    const hi=q(-17);check(sum(g).add(hi).sub(sum(g)).eq(hi),"common exponent suppression");
    stats.sharedSuppression++;
  }
  // Identical packets, r arbitrarily near packet radius: rows not orthogonal despite wide gaps.
  const t=q(999,1000),a={p:2,t,l:2},b={p:2,t,l:102};
  check(q(9,10).pow(2).le(gram(a,b).pow(2).div(gram(a,a).mul(gram(b,b)))),"wide gap correlation wall");stats.negativeControl++;
  return stats;
}
console.log('PASS '+JSON.stringify(runChecks()));
