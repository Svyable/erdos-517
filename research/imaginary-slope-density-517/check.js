'use strict';
function replay() {
  const abs = x => x < 0n ? -x : x;
  const gcd = (a,b) => b === 0n ? abs(a) : gcd(b,a%b);
  const R = (a,b=1n) => { if(!b) throw Error("zero denominator"); if(b<0n){a=-a;b=-b;} const g=gcd(a,b);return [a/g,b/g]; };
  const add=(a,b)=>R(a[0]*b[1]+b[0]*a[1],a[1]*b[1]), neg=a=>R(-a[0],a[1]),
        sub=(a,b)=>add(a,neg(b)), mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]),
        div=(a,b)=>R(a[0]*b[1],a[1]*b[0]), pow=(a,n)=>R(a[0]**BigInt(n),a[1]**BigInt(n)),
        le=(a,b)=>a[0]*b[1]<=b[0]*a[1], eq=(a,b)=>le(a,b)&&le(b,a);
  const zero=R(0n),one=R(1n);
  const Z=(a,b=zero)=>[a,b];
  const za=(a,b)=>Z(add(a[0],b[0]),add(a[1],b[1]));
  const zs=(a,b)=>Z(sub(a[0],b[0]),sub(a[1],b[1]));
  const zm=(a,b)=>Z(sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0])));
  const zscale=(a,r)=>Z(mul(a[0],r),mul(a[1],r));
  const zeq=(a,b)=>eq(a[0],b[0])&&eq(a[1],b[1]);
  const zp=(a,n)=>{let p=Z(one);for(let i=0;i<n;i++)p=zm(p,a);return p;};
  const norm2=a=>add(mul(a[0],a[0]),mul(a[1],a[1]));
  const binom=(n,k)=>{let a=1n;for(let j=1;j<=k;j++)a=a*BigInt(n-j+1)/BigInt(j);return a;};
  const polyEval=(p,z)=>{let a=Z(zero);for(let j=p.length-1;j>=0;j--)a=za(zm(a,z),Z(p[j]));return a;};
  const assert=(x,msg)=>{if(!x)throw Error(msg);};
  let factors=0,shifted=0,zeros=0,norms=0,charges=0,localization=0,complement=0,vanishing=0,fixtures=0;
  for(let seed=1;seed<=120;seed++){
    const S=[...new Set([0,...Array.from({length:3+seed%8},(_,i)=>1+(seed*(i+2)+3*i*i)%31)])].sort((a,b)=>a-b);
    for(const c of [R(BigInt(S[seed%S.length])),R(BigInt(seed%11),2n),R(-BigInt(seed%7),2n)]){
      const ms=S.map(n=>sub(R(BigInt(n)),c)); const e=ms.some(x=>eq(x,zero))?1:0;
      let V=e?[zero,zero,one]:[one];
      for(const m of ms)if(!eq(m,zero)){
        const W=Array.from({length:V.length+2},()=>zero);
        for(let j=0;j<V.length;j++){W[j]=add(W[j],V[j]);W[j+2]=add(W[j+2],div(V[j],mul(m,m)));}
        V=W;
      }
      const Q=V.map((a,i)=>i%2===0&&((i/2+e)%2)?neg(a):a);
      const y=R(BigInt(24*S.length+seed)),d=R(1n,4n),eta=div(R(BigInt(2*S.length)),y);
      const W=Array.from({length:V.length},()=>zero);
      for(let i=0;i<V.length;i++)for(let j=0;j<=i;j++)W[j]=add(W[j],mul(mul(V[i],R(binom(i,j))),pow(y,i-j)));
      assert(le(one,W[0]),"positive product");
      for(const v of W)assert(le(zero,v),"shifted nonnegative coefficient");
      const P=W.map(v=>div(v,W[0]));
      for(const n of S){
        const l=sub(R(BigInt(n)),c);
        assert(zeq(polyEval(Q,Z(l)),Z(zero)),"annihilator root");zeros++;
        assert(zeq(polyEval(V,Z(zero,l)),Z(zero)),"imaginary factor root");factors++;
      }
      for(const a of [-2,0,3]){
        const z=Z(R(BigInt(a),3n),R(BigInt(seed%7-3),5n));
        const iz=Z(neg(z[1]),z[0]);
        const at=za(Z(zero,y),z);
        const vArg=za(Z(y),Z(z[1],neg(z[0])));
        const q0=polyEval(Q,Z(zero,y));
        assert(zeq(polyEval(Q,at),zm(q0,polyEval(P,Z(z[1],neg(z[0]))))),"normalized shift");shifted++;
        const sign=e?R(-1n):one;
        assert(zeq(polyEval(Q,iz),zscale(polyEval(V,z),sign)),"imaginary alignment");factors++;
        assert(zeq(polyEval(Q,at),zscale(polyEval(V,vArg),sign)),"shifted alignment");factors++;
      }
      let fact=1n, C=zero;
      for(let j=0;j<P.length;j++){if(j)fact*=BigInt(j);C=add(C,mul(mul(P[j],R(fact)),pow(div(one,d),j)));}
      const gap=sub(d,eta);
      assert(le(C,div(d,gap)),"Laplace norm");
      assert(le(sub(C,one),div(eta,gap)),"constant-subtracted norm");norms+=2;
      fixtures++;
    }
  }
  for(let n=1;n<=22;n++){
    const B=z=>{let p=Z(zero);for(let k=n;k<2*n;k++)
      p=za(p,zscale(zm(zp(z,k),zp(zs(Z(one),z),2*n-1-k)),R(binom(2*n-1,k))));return p;};
    const lim=pow(R(9n,16n),2*n);
    for(let x=-4;x<=4;x++)for(let y=-4;y<=4;y++)if(x*x+y*y<=16){
      const z=Z(R(BigInt(x),32n),R(BigInt(y),32n)),other=zs(Z(one),z);
      const a=B(z),b=B(other);
      assert(zeq(za(a,b),Z(one)),"complement");complement++;
      assert(le(norm2(a),lim),"inner localization");localization++;
      assert(le(norm2(zs(b,Z(one))),lim),"exterior localization");localization++;
    }
    const coeff=Array.from({length:2*n},()=>0n);
    for(let k=n;k<2*n;k++)for(let j=0;j<=2*n-1-k;j++)
      coeff[k+j]+=binom(2*n-1,k)*binom(2*n-1-k,j)*(j%2?-1n:1n);
    for(let k=0;k<n;k++){assert(coeff[k]===0n,"Taylor lock");vanishing++;}
  }
  for(let d=1n;d<=12n;d++)for(let t=1n;t<=24n;t++)for(let e=0n;e<=20n;e++){
    if(t>=d||d-t<=e*t){
      assert(d<=(1n+e)*t,"constant-subtracted charge");charges++;
      const C=3n, rho=R(t,C);
      assert(le(R(d,(1n+e)*C),rho),"density bridge");charges++;
    }
  }
  return {fixtures,factors,shifted,zeros,norms,charges,localization,complement,vanishing};
}
console.log(JSON.stringify(replay()));
