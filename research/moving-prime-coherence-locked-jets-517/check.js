// Exact finite regression; factorial-normalized Taylor and log coefficients.
'use strict';
function run(assert) {
const counts={prescriptions:0,expReplay:0,sectionMoments:0,witnessLanes:0,witnessBudget:0,majorants:0};
const fact=[1n], C=[[1n]];
for(let n=1;n<=160;n++){
  fact.push(fact[n-1]*BigInt(n));
  C.push(Array.from({length:n+1},(_,k)=>(C[n-1][k-1]||0n)+(C[n-1][k]||0n)));
}
function prescribe(N, choose){
  const a=[1n],g=[0n];
  for(let n=1;n<=N;n++){
    let s=0n;
    for(let k=1;k<n;k++)s+=C[n-1][k-1]*g[k]*a[n-k];
    const v=choose(n);
    if(v.a!==undefined){a[n]=v.a;g[n]=v.a-s;assert.equal(a[n],v.a);}
    else{g[n]=v.g;a[n]=v.g+s;assert.equal(g[n],v.g);}
    counts.prescriptions++;
  }
  const b=[1n];
  for(let n=1;n<=N;n++){
    b[n]=0n;
    for(let k=1;k<=n;k++)b[n]+=C[n-1][k-1]*g[k]*b[n-k];
    assert.equal(b[n],a[n]);counts.expReplay++;
  }
  for(const m of [...new Set([1,Math.floor(N/3),Math.floor(2*N/3),N])]){
    const s=[0n];
    for(let n=1;n<=m;n++){
      s[n]=-a[n];
      for(let k=1;k<n;k++)s[n]-=C[n-1][k]*a[k]*s[n-k];
      assert.equal(s[n],-g[n]);counts.sectionMoments++;
    }
  }
  return {a,g};
}
for(const d of [3,5,7]){
  const P=d*d,N=2*P+3*d,A=BigInt(d**3);
  for(let seed=1;seed<=5;seed++){
    const x=prescribe(N,n=>{
      if(n<=2)return {a:BigInt(n*seed)};
      if(n%d!==0)return {a:0n};
      if(n>=P&&n<=2*P)return {g:fact[n]*A};
      return {a:BigInt(seed)};
    });
    assert.equal(x.a[1],BigInt(seed));
    for(let p=P;p<=2*P;p+=d)assert.equal(x.g[p],fact[p]*A);
  }
}
for(let seed=1;seed<=8;seed++){
  const x=prescribe(9,n=>n%3?{a:BigInt(seed)}:{g:fact[n]});
  const y=prescribe(35,n=>n<=9?{a:x.a[n]}:n<=12?{a:BigInt(seed)}:
    n%13?{a:0n}:{g:fact[n]*BigInt(seed)});
  for(let n=1;n<=9;n++){assert.equal(x.g[n],y.g[n]);counts.sectionMoments++;}
}
for(let d=2;d<=40;d++){
  const P=BigInt(d*d),A=BigInt(d**3),D=BigInt(d),N=60n*P*A;
  for(let p=P;p<=2n*P;p+=D){
    for(let a=0n;a<p;a+=D){
      const count=(N-1n-a)/p+1n;
      assert(count-(D+1n)>=A/40n+1n);counts.witnessLanes++;
    }
  }
  assert(N>D*(D+1n));assert(N/D-(D+1n)>0n);
  assert(4n*P*P<N);counts.witnessBudget+=3;
  if(d>=8){assert(16n*4n<=2n**D);counts.majorants++;}
  if(d>=5){assert(4096n*2n*(D+1n)*A<=2n**P);counts.majorants++;}
}
return counts;
}
console.log(JSON.stringify(run(require('node:assert/strict'))));
