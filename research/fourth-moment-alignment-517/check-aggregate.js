"use strict";
function run(){
  const assert=(x,m)=>{if(!x)throw Error(m)};
  let seed=271828183n;const rand=n=>{seed=(1664525n*seed+1013904223n)%4294967296n;return Number(seed%BigInt(n))};
  const counts={families:0,admissible:0,nonzeroMean:0,globalEvent:0,conditionalCount:0,meanPenalty:0,excluded:0};
  for(let trial=0;trial<12000;trial++){
    const J=1+rand(12),w=1+rand(18),W=BigInt(J*w);
    const groups=Array.from({length:J},()=>Array.from({length:w},()=>BigInt(rand(13)-6)));
    if(trial%3===0)for(let i=0;i<J;i++)for(let j=0;j+1<w;j+=2)groups[i][j+1]=-groups[i][j];
    const xs=groups.flat();
    const M=k=>xs.reduce((s,x)=>s+x**BigInt(k),0n);
    const s1=M(1),s2=M(2),s4=M(4);counts.families++;
    if(s2===0n||16n*s4*s1*s1>s2**3n){counts.excluded++;continue}
    counts.admissible++;if(s1!==0n)counts.nonzeroMean++;
    const evs=groups.map(g=>BigInt(g.filter(x=>x>0n&&64n*s4*W*W*x*x>=s2**3n).length));
    const ev=evs.reduce((s,x)=>s+x,0n);
    assert(16n*s4*ev>=s2*s2,"global positive event");counts.globalEvent++;
    const good=BigInt(evs.filter(e=>32n*s4*W*e>=s2*s2*BigInt(w)).length);
    assert(32n*s4*W*good>=s2*s2*BigInt(J),"conditional event fraction");counts.conditionalCount++;
    const means=groups.map(g=>g.reduce((s,x)=>s+x,0n));
    const negative=means.reduce((s,x)=>s+(x<0n?-x:0n),0n);
    assert(negative*negative<=BigInt(J)*means.reduce((s,x)=>s+x*x,0n),"negative mean penalty");counts.meanPenalty++;
  }
  return counts;
}
console.log(JSON.stringify(run()));
