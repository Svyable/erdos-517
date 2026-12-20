// Exact arithmetic regressions for the dyadic-median log localization note.
// These checks are finite algebra, not an analytic proof or kernel replay.
"use strict";
const assert = require("node:assert/strict");
let counts = { odds:0, transport:0, medianOrder:0, geometric:0, budget:0, spike:0 };
function scaled(w,p,q) {
  const N=BigInt(w.length-1);
  return w.map((a,n)=>a*p**BigInt(n)*q**(N-BigInt(n)));
}
function sum(a) { return a.reduce((x,y)=>x+y,0n); }
function high(a,C) { return sum(a.slice(C+1)); }
const grid=[[1n,4n],[1n,2n],[1n,1n],[3n,2n],[2n,1n],[4n,1n]];
for(let mask=1;mask<256;mask++){
  for(let weighted=0;weighted<2;weighted++){
    const w=Array.from({length:8},(_,i)=>((mask>>i)&1)?BigInt(weighted?(i+1)**2:1):0n);
    const frames=grid.map(([p,q])=>scaled(w,p,q));
    for(let k=0;k<frames.length;k++){
      const a=frames[k], E=sum(a);
      for(let C=0;C<7;C++){
        assert(high(a,C+1)<=high(a,C));counts.medianOrder++;
        for(let l=k+1;l<frames.length;l++){
          const b=frames[l], B=sum(b);
          assert(high(b,C)*E>=high(a,C)*B);counts.odds++;
          if(2n*high(b,2*C)<=B){
            const [p,q]=grid[k], [s,t]=grid[l];
            // E(r) >= E(R)/(2 (R/r)^(4C)); variables are squared radii.
            const d=BigInt(2*C);
            assert(2n*E*t**7n*(s*q)**d >= B*q**7n*(t*p)**d);
            counts.transport++;
          }
        }
      }
    }
  }
}
for(let j=1n;j<=80n;j++){
  const C=2n**j, b=j*j, L=3n*j**3n;
  assert(L===3n*j*b);
  for(let groups=1n;groups<=24n;groups++){
    // A full block of b terms has each weight <= 2^(-3j-k).
    const den=C**3n*2n**(groups-1n);
    let numerator=0n;
    for(let k=0n;k<groups;k++) numerator+=b*2n**(groups-1n-k);
    assert(numerator*C**3n<2n*b*den);counts.geometric++;
  }
  if(j>=2n){
    // 1/j^2 <= 1/[j(j-1)], whose sum telescopes.
    assert(j*(j-1n)<=j*j);counts.budget++;
  }
}
let fact=1n;for(let n=1n;n<=17n;n++)fact*=n;
assert(4n**17n<fact);counts.spike++;
assert(16n*16n<18n**2n);counts.spike++;
// q=2^(j-4), C=16q; q exceeds the logarithmic bandwidth cutoff.
for(let j=20n;j<=80n;j++){
  const q=2n**(j-4n);assert(q>=3n*j**3n);counts.spike++;
}
console.log(JSON.stringify(counts));
