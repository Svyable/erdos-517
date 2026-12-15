'use strict';
function check517() {
  "use strict";
  const assert=(b,s)=>{if(!b)throw Error(s)};
  const stats={tuples:0,relationFree:0,compressionEntries:0,centralCoefficients:0,weightedAverages:0,pointwise:0,cutoffs:0,phaseControls:0};
  const binom=(n,k)=>{let b=1n;for(let i=1;i<=k;i++)b=b*BigInt(n-i+1)/BigInt(i);return b};
  function* vectors(k,lo,hi,p=[]){if(!k){yield p;return}for(let i=lo;i<=hi;i++)yield* vectors(k-1,lo,hi,[...p,i])}
  const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
  const conv=(a,b)=>{let c=new Map();for(const [i,x] of a)for(const [j,y] of b)c.set(i+j,(c.get(i+j)||0n)+x*y);return c};
  const fixtures=[
    {d:6,k:2,L:1,U:[0,2,5,9],w:[1,4,2,3]},
    {d:13,k:2,L:2,U:[0,1,8,14],w:[8,1,3,1]},
    {d:11,k:3,L:1,U:[0,4,9,15],w:[2,7,1,4]},
    {d:8,k:3,L:2,U:[0,3,10],w:[4,1,6]},
    {d:60,k:2,L:1,U:[0,87],w:[1,99]},
    {d:40,k:2,L:2,U:[0,1],w:[9,1]},
    {d:3,k:1,L:3,U:[0,2,5,9],w:[1,1,1,1]}
  ];
  for(const {d,k,L,U,w} of fixtures){
    const forms=[...vectors(k,-L,L)].filter(v=>v.some(Boolean));
    let bad=0,removed=0,total=0;
    const W=w.reduce((s,x)=>s+x,0);
    for(const p of vectors(k,d,2*d-1)){
      stats.tuples++;total++;
      const f=forms.map(v=>dot(v,p)),rel=f.includes(0),mask=new Set(f.filter(Boolean));
      if(rel)bad++;
      const good=U.filter(i=>!U.some(j=>i!==j&&mask.has(i-j)));
      removed+=U.reduce((s,i,j)=>s+(good.includes(i)?0:w[j]),0);
      if(rel)continue;
      stats.relationFree++;
      let poly=new Map([[0,1n]]);
      for(let j=0;j<k;j++){let s=(j%2? -1n:1n);let b=new Map([[0,2n],[p[j],s],[-p[j],s]]);for(let l=0;l<L;l++)poly=conv(poly,b)}
      const c=binom(2*L,L)**BigInt(k);
      assert(poly.get(0)===c,"zero-frequency coefficient");stats.centralCoefficients++;
      for(const i of good)for(const j of good){assert((poly.get(i-j)||0n)===(i===j?c:0n),"good scalar compression");stats.compressionEntries++}
    }
    const bound=forms.length*d**(k-1);
    assert(bad<=bound,"relation counting");
    assert(removed<=W*(U.length-1)*bound,"weighted deletion counting");
    assert(total===d**k,"tuple enumeration");
    stats.weightedAverages+=2;
  }
  for(const k of [1,2,3,4])for(const den of [4,8,16])for(const L of [1,3,7]){
    for(const x of vectors(k,0,den)){
      const n=x.reduce((s,y)=>s*BigInt(y)**BigInt(L),1n);
      const D=BigInt(den)**BigInt(k*L);
      const E=x.every(y=>y>=den-1);
      const beta=BigInt(den-1)**BigInt(L)*BigInt(den)**BigInt((k-1)*L);
      assert(n<=D && (E||n<=beta),"polynomial minorant of intersection");stats.pointwise++;
    }
  }
  for(const k of [1,2,3,4])for(const den of [2,4,8,16]){
    let L=1;
    while(2n*BigInt(den-1)**BigInt(L)*4n**BigInt(k*L)>BigInt(den)**BigInt(L)*binom(2*L,L)**BigInt(k))L++;
    assert(L<=16*k*k*den*den,"explicit L cutoff");
    assert(binom(2*L,L)*BigInt(2*L+1)>=4n**BigInt(L),"central binomial lower bound");stats.cutoffs++;
  }
  for(let n=-64;n<=64;n++){let d=64n,x=BigInt(n);assert(9n*d*d-8n*(d*d+x*d-2n*x*x)===(4n*x-d)**2n,"incompatible phase maximum");stats.phaseControls++}
  return stats;
}
console.log(JSON.stringify(check517()));
