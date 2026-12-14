'use strict';
function replay(){
  const assert=(b,msg)=>{if(!b)throw Error(msg)};
  const counts={fixtures:0,minor:0,matching:0,gram:0,radial:0,trace:0,precondition:0,squareCapacity:0};
  function det(A){
    if(A.length===0)return 1n;
    let ans=0n;for(let j=0;j<A.length;j++){if(A[0][j]===0n)continue;const B=A.slice(1).map(row=>row.filter((_,k)=>k!==j));ans+=(j%2?-1n:1n)*A[0][j]*det(B);}
    return ans;
  }
  function gram(C,J){return Array.from({length:J},(_,i)=>Array.from({length:J},(_,j)=>C.reduce((s,row)=>s+row[i]*row[j],0n)))}
  function sub(A,B){return A.map((r,i)=>r.map((x,j)=>x-B[i][j]))}
  function mul(A,B){return A.map(r=>B[0].map((_,j)=>r.reduce((s,x,k)=>s+x*B[k][j],0n)))}
  function conv(a,b){let c=Array(a.length+b.length-1).fill(0n);a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]+=x*y));return c}
  function shift(a,J,L){return Array.from({length:L+1},(_,i)=>Array.from({length:J},(_,j)=>a[i-j]??0n))}
  function choose(n,k,lo=0,arr=[],out=[]){if(k===0){out.push(arr);return out}for(let i=lo;i<=n-k;i++)choose(n,k-1,i+1,[...arr,i],out);return out}
  function matching(C,used=0,j=0){
    if(j===C[0].length)return true;
    for(let i=0;i<C.length;i++)if(!(used&(1<<i))&&C[i][j]!==0n&&matching(C,used|(1<<i),j+1))return true;
    return false
  }
  const sumSq=C=>C.reduce((s,r)=>s+r.reduce((t,x)=>t+x*x,0n),0n);
  for(let seed=1;seed<=96;seed++){
    let J=1+seed%4,K=(seed*3)%6,N=J+K-1,L=2+seed%5;
    let a=[1n];for(let n=1;n<=L;n++)a.push(BigInt((seed*11+n*n*7+n*3)%7-3)*( (seed+n)%3===0?0n:1n));
    // Same unit-circle modulus: |2w-1|=|2-w|, without any assumption on roots of a.
    let f=conv([-1n,2n],a),o=conv([2n,-1n],a);
    let C=shift(f,J,Math.max(N,f.length+J-2)),CO=shift(o,J,Math.max(N,o.length+J-2));
    let G=gram(C,J),GO=gram(CO,J),C0=C.slice(0,N+1),C1=C.slice(N+1),B=gram(C0,J),E=sub(G,B);
    let dG=det(G),dB=det(B);assert(dG>0n&&dB>=0n,"positive determinant");
    for(let i=0;i<J;i++)for(let j=0;j<J;j++){assert(G[i][j]===GO[i][j],"reflected Gram");counts.gram++;}
    let total=0n,dmax=-Infinity;
    for(let I of choose(N+1,J)){
      let M=I.map(i=>C0[i]),d=I.reduce((s,i)=>s+i,0)-J*(J-1)/2;
      let D=det(M);total+=D*D;
      let match=matching(M);if(D!==0n)assert(match,"minor matching");
      if(match)dmax=Math.max(dmax,d);counts.minor++;
    }
    assert(total===dB,"Cauchy-Binet");counts.gram++;
    let f2=f.map((x,n)=>x*2n**BigInt(n)),C2=shift(f2,J,N),D2=det(gram(C2,J));
    if(dmax!==-Infinity){
      assert(dmax<=J*K,"degree cap");
      assert(D2<=dB*2n**BigInt(2*dmax),"radial degree transport");
      // Physical normalization m=1, normalized comparison after clearing denominators.
      let dm=dmax-J;
      if(dm>=0)assert(D2<=dB*2n**BigInt(2*J+2*dm),"physical degree");
      else assert(D2*2n**BigInt(-2*dm)<=dB*2n**BigInt(2*J),"negative physical degree");
      counts.radial+=2;
    } else {assert(dB===0n&&D2===0n,"no matching");counts.matching++;}
    // Numerator of eta via determinant directional derivative (replace one column).
    let etaNum=0n;
    for(let j=0;j<J;j++){let X=G.map((r,i)=>r.map((v,k)=>k===j?E[i][k]:v));etaNum+=det(X)}
    assert(etaNum>=0n&&etaNum<=BigInt(J)*dG,"trace range");
    assert(dB>=dG-etaNum,"removed-row product bound");
    if(dB===0n)assert(etaNum>=dG,"singular loss");
    counts.trace+=2+(dB===0n?1:0);
    // Integer-scaled inverse of T_J(o); constant o0=2.
    const scale=2n**BigInt(J);
    let v=[scale/2n];
    for(let n=1;n<J;n++){let t=0n;for(let j=1;j<=n;j++)t+=(o[j]??0n)*v[n-j];assert(t%2n===0n,"integer scaling");v.push(-t/2n)}
    let W=shift(v,J,J-1),T=shift(o,J,J-1),TW=mul(T,W);
    for(let i=0;i<J;i++)for(let j=0;j<J;j++){assert(TW[i][j]===(i===j?scale:0n),"triangular inverse");counts.precondition++}
    let zNum=sumSq(mul(C1,W));assert(etaNum*scale*scale<=dG*zNum,"preconditioned tail");
    counts.precondition++;counts.fixtures++;
  }
  for(let K=1;K<=2500;K++){let n=Math.floor(Math.sqrt(K))**2;
    assert(n<=K&&(K-n)*(K-n)<=4*K,"square gap");
    for(let J=1;J<=12;J++){assert(n+J-1<=J+K-1,"all shifts fit");counts.squareCapacity++;}
  }
  return counts;
}
console.log(JSON.stringify(replay()));
