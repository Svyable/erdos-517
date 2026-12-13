function check(){
  const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
  const Q=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d}const g=gcd(n,d);return [n/g,d/g]};
  const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a),zero=Q(0),one=Q(1);
  const C=(a,b=0,d=1)=>[Q(a,d),Q(b,d)],ca=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])],cs=(a,b)=>[sub(a[0],b[0]),sub(a[1],b[1])],cm=(a,b)=>[sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0]))],cn=a=>add(mul(a[0],a[0]),mul(a[1],a[1])),cp=(a,n)=>{let x=C(1);for(let j=0;j<n;j++)x=cm(x,a);return x};
  const pts=[C(1),C(-1),C(0,1),C(3,4,5),C(5,12,13),C(3,-4,5)];
  function assert(b,m){if(!b)throw Error(m)}
  let chord=0,determinant=0,collision=0,locked=0;
  for(const z of pts){assert(eq(cn(z),one),"unit");for(let J=1;J<=12;J++)for(let d=1;d<=8;d++){
    const a=cn(cs(cp(z,J),C(1))),b=cn(cs(cp(z,J+d),C(1))),c=cn(cs(cp(z,d),C(1)));
    const diff=sub(sub(c,a),b);
    assert(le(diff,zero)||le(mul(diff,diff),mul(Q(4),mul(a,b))),"chord");chord++;
  }}
  function comb(a,k,start=0){if(k===0)return [[]];let out=[];for(let i=start;i<=a.length-k;i++)for(const t of comb(a,k-1,i+1))out.push([a[i],...t]);return out}
  function perms(a){if(!a.length)return [[]];return a.flatMap((v,i)=>perms(a.filter((_,j)=>i!==j)).map(t=>[v,...t]))}
  function choose(n,k){if(k>n)return 0n;let r=1n;for(let j=1;j<=k;j++)r=r*BigInt(n-j+1)/BigInt(j);return r}
  for(let s=2;s<=4;s++){
    const ps=perms(Array.from({length:s},(_,i)=>i));
    for(const tail of comb([1,2,3,4,5,6],s-1)){
      const es=[0,...tail];
      let B=0n;for(const p of ps){let v=1n;for(let j=0;j<s;j++)v*=choose(es[p[j]],j);B+=v}
      for(const xs of [...comb(pts,s),[pts[0],pts[0],...pts.slice(2,s)]]){
        let D=C(0);for(const p of ps){let inv=0,v=C(1);for(let i=0;i<s;i++){v=cm(v,cp(xs[i],es[p[i]]));for(let j=i+1;j<s;j++)if(p[i]>p[j])inv++}D=inv%2?cs(D,v):ca(D,v)}
        let bound=Q(B*B);for(let i=0;i<s;i++)for(let j=i+1;j<s;j++)bound=mul(bound,cn(cs(xs[i],xs[j])));
        assert(le(cn(D),bound),"determinant");determinant++;
        if(eq(bound,zero)){assert(eq(cn(D),zero),"collision");collision++}
      }
    }
  }
  for(let d=1;d<=4;d++)for(let s=2;s<=4;s++)for(let extra=0;extra<=5;extra++){
    const M=d*(s-1)+extra,J=M+1,N=J+d,T=Array.from({length:N+1},(_,i)=>Q(i===0?1:i%d===0&&i/d<s?(i/d)%2?-2:3:0));
    const g=Array.from({length:N+1},()=>zero);
    for(let k=1;k<=M;k++){let v=mul(Q(k),T[k]);for(let j=1;j<k;j++)v=sub(v,mul(Q(j),mul(g[j],T[k-j])));g[k]=mul(Q(1,k),v)}
    g[J]=Q(7);g[J+d]=Q(7);
    const a=[one];for(let k=1;k<=N;k++){let v=zero;for(let j=1;j<=k;j++)v=add(v,mul(Q(j),mul(g[j],a[k-j])));a.push(mul(Q(1,k),v))}
    for(let k=0;k<=M;k++){assert(eq(a[k],T[k]),"locked jet");locked++}
  }
  return {chord,determinant,collision,locked,total:chord+determinant+collision+locked};
}
console.log(JSON.stringify(check()));
