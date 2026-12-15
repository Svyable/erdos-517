"use strict";
function run(){
  const assert=(ok,msg)=>{if(!ok)throw Error(msg)};
  const add=(P,n,c)=>P.set(n,(P.get(n)||0n)+c);
  const mul=(P,Q)=>{const R=new Map();for(const [a,x] of P)for(const [b,y] of Q)add(R,a+b,x*y);return R};
  const val=(P,n)=>P.get(n)||0n;
  const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
  function tuples(A,k,fn,p=[]){if(p.length===k){fn(p);return}for(const x of A)tuples(A,k,fn,[...p,x])}
  const forms=k=>{const f=[];tuples([-4,-3,-2,-1,0,1,2,3,4],k,b=>{const l=b.reduce((s,x)=>s+Math.abs(x),0);if(l>0&&l<=4)f.push(b)});return f};
  const D=[1,2,3,5,7,10,14,19,23,29,31,37];
  const W=D.map((_,i)=>BigInt(1+i%4)), total=W.reduce((a,b)=>a+b,0n), max=4n;
  const counts={tuples:0,relationFree:0,fourthMoments:0,compressionEntries:0,formIncidence:0,weightedIncidence:0,discreteMomentLaws:0,eventChecks:0,perturbation:0};
  for(let k=1;k<=3;k++){
    const f=forms(k);assert(f.length<=30*k**4,"form count");
    const hist=f.map(()=>new Map()), weighted=f.map(()=>new Map());
    tuples(D,k,p=>{
      counts.tuples++;const freq=f.map(b=>dot(b,p)), relationFree=!freq.includes(0);
      const wt=p.reduce((a,x)=>a*W[D.indexOf(x)],1n);
      freq.forEach((m,i)=>{add(hist[i],m,1n);add(weighted[i],m,wt)});
      const mask=new Set(freq.filter(m=>m!==0));
      for(const U of [[0,1,4,17,101,203,407],[0,200,400,600]]){
        const good=U.filter(i=>!U.some(j=>j!==i&&mask.has(i-j)));
        for(const a of [Array(k).fill(1n),Array.from({length:k},(_,i)=>BigInt((i%2?-1:1)*(i+2)))]){
          const X=new Map();p.forEach((q,i)=>{add(X,q,a[i]);add(X,-q,a[i])});
          const Y=mul(X,X), Z=mul(Y,Y);
          if(relationFree){
            const s=a.reduce((z,c)=>z+c*c,0n), q=a.reduce((z,c)=>z+c**4n,0n);
            assert(val(Y,0)===2n*s,"second moment");
            assert(val(Z,0)===12n*s*s-6n*q,"fourth moment");
            assert(val(Z,0)<=3n*val(Y,0)**2n,"kurtosis");counts.fourthMoments++;
          }
          for(const i of good)for(const j of good)for(const P of [X,Y,Z]){
            assert(val(P,i-j)===(i===j?val(P,0):0n),"scalar compression");counts.compressionEntries++;
          }
        }
      }
      if(relationFree)counts.relationFree++;
    });
    for(let i=0;i<f.length;i++){
      for(const c of hist[i].values()){assert(c<=BigInt(D.length)**BigInt(k-1),"uniform incidence");counts.formIncidence++}
      for(const c of weighted[i].values()){assert(c<=max*total**BigInt(k-1),"weighted incidence");counts.weightedIncidence++}
    }
  }
  // Exhaust small exact discrete laws. Counts replace normalized probabilities.
  tuples([0,1,2,3,4],5,cs=>{
    const xs=[-2n,-1n,0n,1n,2n], c=cs.map(BigInt), w=c.reduce((a,b)=>a+b,0n);
    if(!w)return;
    const moment=m=>xs.reduce((s,x,i)=>s+c[i]*x**BigInt(m),0n);
    if(moment(1)!==0n)return;
    const m2=moment(2),m4=moment(4);if(!m2)return;
    counts.discreteMomentLaws++;
    // a^2 = sigma^6/(16 E X^4); alpha = sigma^4/(16 E X^4).
    const ev=xs.reduce((s,x,i)=>s+(x>0n&&16n*m4*w*w*x*x>=m2**3n?c[i]:0n),0n);
    assert(16n*m4*w*ev>=m2*m2*w,"general moment event");counts.eventChecks++;
    if(m4*w<=3n*m2*m2){
      const ev3=xs.reduce((s,x,i)=>s+(x>0n&&48n*w*x*x>=m2?c[i]:0n),0n);
      assert(48n*ev3>=w,"kurtosis-three event");counts.eventChecks++;
    }
  });
  // Change only a relation: (1,5) is fourth-order free; (1,3) is not.
  for(const p of [[1,5],[1,3]]){
    const X=new Map();p.forEach(q=>{add(X,q,1n);add(X,-q,1n)});
    const Y=mul(X,X),Z=mul(Y,Y);
    assert(val(Y,0)===4n,"equal variance");
    assert(val(Z,0)===(p[1]===5?36n:44n),"resonant fourth moment");counts.perturbation++;
  }
  // Exact amplitude control: weights of exp(A z^q) peak at A-1,A
  // for integral A. Adjacent squared-weight ratio = A^2/(n+1)^2.
  for(let A=2n;A<=30n;A++)for(let n=0n;n<=2n*A;n++){
    assert((A*A>(n+1n)**2n)===(n+1n<A),"coefficient ratio sign");counts.perturbation++;
  }
  return counts;
}
console.log(JSON.stringify(run()));
