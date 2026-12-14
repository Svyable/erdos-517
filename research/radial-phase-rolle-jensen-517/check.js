'use strict';
function replay(){
  const A=(a,b)=>a<0n?-a:a; const gcd=(a,b)=>b===0n?A(a):gcd(b,a%b);
  const R=(a,b=1n)=>{if(b===0n)throw Error("zero denominator");if(b<0n){a=-a;b=-b}const g=gcd(a,b);return[a/g,b/g]};
  const add=(a,b)=>R(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>R(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]),div=(a,b)=>R(a[0]*b[1],a[1]*b[0]);
  const le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a);
  const zero=R(0n),one=R(1n),Z=(a,b=zero)=>[a,b];
  const za=(a,b)=>Z(add(a[0],b[0]),add(a[1],b[1])),zm=(a,b)=>Z(sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0]))),zc=a=>Z(a[0],neg(a[1])),zs=(a,s)=>Z(mul(a[0],s),mul(a[1],s)),ze=(a,b)=>eq(a[0],b[0])&&eq(a[1],b[1]),zp=(a,n)=>{let v=Z(one);for(let i=0;i<n;i++)v=zm(v,a);return v;};
  const zd=(a,b)=>zs(zm(a,zc(b)),div(one,add(mul(b[0],b[0]),mul(b[1],b[1]))));
  const choose=(n,k)=>{let x=1n;for(let i=1;i<=k;i++)x=x*BigInt(n-i+1)/BigInt(i);return x;};
  const assert=(x,msg)=>{if(!x)throw Error(msg);};
  let fixtures=0,weights=0,sharp=0,eliminations=0,reflections=0,compositions=0,powerSums=0,nested=0,locked=0,charges=0;
  for(let seed=1;seed<=150;seed++){
    const S=[...new Set([0,...Array.from({length:4+seed%8},(_,i)=>(seed*(i+3)+5*i*i)%37+1)])].sort((a,b)=>a-b);
    const d=S[1+seed%(S.length-1)],prior=S.filter(n=>n<d),k=prior.length;
    const coeff=Array.from({length:S[S.length-1]+1},(_,i)=>S.includes(i)?Z(R(BigInt(1+(i+seed)%7)),R(BigInt((2*i+seed)%9-4),3n)):Z(zero));
    const w=j=>prior.reduce((p,s)=>mul(p,R(BigInt(d+j-s),BigInt(d-s))),one);
    for(let j=0;j<=48;j++){assert(le(w(j),R(choose(j+k,k))),"gap binomial envelope");weights++;}
    const ad=coeff[d],scale=prior.reduce((p,s)=>p*BigInt(d-s),1n);
    const H=coeff.slice(d).map((a,j)=>zs(zd(a,ad),w(j)));
    let out=coeff;
    for(const s of prior)out=out.map((a,n)=>zs(a,R(BigInt(n-s))));
    for(let n=0;n<coeff.length;n++){const expected=n<d?Z(zero):zs(zm(ad,H[n-d]),R(scale));assert(ze(out[n],expected),"Euler elimination");eliminations++;}
    const rotations=[Z(one),Z(zero,one),Z(R(3n,5n),R(4n,5n))];
    for(const t of rotations){
      const rot=zp(t,d);
      for(const ph of rotations){
        const beta=zm(zm(ad,rot),zc(ph));
        // beta is unnormalized: its magnitude is |a_d|; real projection uses that scale.
        const p=coeff.map((a,n)=>zm(zm(a,zp(t,n)),zc(ph))[0]);
        let q=p;
        for(const s of prior)q=q.map((a,n)=>mul(a,R(BigInt(n-s))));
        for(let n=d;n<coeff.length;n++){
          const complex=zm(zm(beta,H[n-d]),zp(t,n-d));
          const reflected=zs(za(complex,zc(complex)),R(1n,2n));
          assert(eq(reflected[1],zero)&&eq(q[n],mul(reflected[0],R(scale))),"real reflected elimination");reflections++;
        }
      }
    }
    fixtures++;
  }
  for(let k=0;k<=20;k++)for(let j=0;j<=40;j++){
    let w=one;for(let s=1;s<=k;s++)w=mul(w,R(BigInt(s+j),BigInt(s)));
    assert(eq(w,R(choose(j+k,k))),"consecutive equality");sharp++;
  }
  for(let k=0;k<=20;k++){
    let p=Array.from({length:41},(_,j)=>j===0?1n:0n);
    for(let m=0;m<=k;m++){
      let q=0n;p=p.map(x=>{q+=x;return q;});
    }
    for(let j=0;j<=40;j++){assert(p[j]===choose(j+k,k),"geometric composition");compositions++;}
  }
  const logDer=(p,N)=>{const l=Array(N+1).fill(zero);for(let m=1;m<=N;m++){
    let x=mul(R(BigInt(m)),p[m]||zero);
    for(let j=1;j<=m;j++)x=sub(x,mul(p[j]||zero,l[m-j]));
    l[m]=div(x,p[0]);
  }return l;};
  for(let seed=1;seed<=160;seed++){
    const invRoots=Array.from({length:2+seed%10},(_,j)=>BigInt((seed*(j+1))%11-5)||1n);
    let p=[one];
    for(const b of invRoots){
      const q=Array(p.length+1).fill(zero);
      for(let j=0;j<p.length;j++){q[j]=add(q[j],p[j]);q[j+1]=sub(q[j+1],mul(p[j],R(b)));}
      p=q;
    }
    const n=p.length-1,aug=p.concat([R(BigInt(seed),7n),R(-BigInt(seed),11n)]);
    const l=logDer(p,n),m=logDer(aug,n);
    for(let j=1;j<=n;j++){
      const moment=R(-invRoots.reduce((s,b)=>s+b**BigInt(j),0n));
      assert(eq(l[j],moment),"root power sum");powerSums++;
      assert(eq(l[j],m[j]),"nested prefix invariance");nested++;
    }
  }
  for(let L=1;L<=60;L++){
    const a=[one];
    for(let n=1;n<=L+1;n++){
      let x=zero;for(let j=1;j<=Math.min(n,L);j++)x=sub(x,a[n-j]);
      a.push(div(x,R(BigInt(n))));
    }
    for(let n=1;n<=L+1;n++){
      const target=n===1?R(-1n):n===L+1?R(1n,BigInt(L+1)):zero;
      assert(eq(a[n],target),"locked exponential");locked++;
    }
  }
  for(let k=0n;k<=24n;k++)for(let b=0n;b<=36n;b++)for(let v=0n;v<=240n;v+=3n){
    if(v<=k+(k+1n)*b){assert(le(R(v-b,1n+b),R(k)),"phase count inversion");charges++;}
  }
  return {fixtures,weights,sharp,eliminations,reflections,compositions,powerSums,nested,locked,charges};
}
console.log(JSON.stringify(replay()));
