"use strict";
console.log((function weighted(){
  const ok=(c,s)=>{if(!c)throw Error(s)};
  const sum=a=>a.reduce((x,y)=>x+y,0n);
  const sq=x=>x*x;
  let fixtures=0,overlaps=0,incidence=0,markov=0;
  // Nonnegative integer square-root leverages; scaling by J cancels.
  for(let code=0;code<4096;code++){
    let v=code;const w=Array.from({length:6},()=>{let t=BigInt(v%4);v=Math.floor(v/4);return t});
    const E=sum(w.map(sq)),K=BigInt(w.filter(t=>t>0n).length);
    const W=d=>sum(w.map((x,i)=>i+d>=0&&i+d<w.length?x*w[i+d]:0n));
    const load=d=>sum(w.map((x,i)=>i+d>=0&&i+d<w.length&&w[i+d]>0n?sq(x):0n));
    let all=0n;
    for(let d=-5;d<=5;d++){
      const z=W(d);ok(z===W(-d),"reflection");
      ok(sq(z)<=load(d)*load(-d),"endpoint leverage");
      ok(z<=E,"overlap cap");all+=z;overlaps+=3;
    }
    ok(all===sq(sum(w)),"ordered pair sum");ok(all<=K*E,"support Cauchy");incidence+=2;
    for(let a=1;a<=5;a++){
      const B=Array.from({length:6-a},(_,i)=>a+i);
      const mass=sum(B.map(p=>6n*W(p)+W(2*p)));
      ok(mass<=7n*all,"band total");
      const bad=B.filter(p=>6n*W(p)+W(2*p)>=E);
      ok(BigInt(bad.length)*E<=mass,"deterministic exceptional count");markov+=2;
    }
    fixtures++;
  }
  return {fixtures,overlaps,incidence,markov};
})());
