'use strict';
function replay(){
 const abs=x=>x<0n?-x:x;
 const gcd=(a,b)=>b===0n?abs(a):gcd(b,a%b);
 const R=(a,b=1n)=>{if(b===0n)throw Error("zero denominator");if(b<0n){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g]};
 const add=(a,b)=>R(a[0]*b[1]+b[0]*a[1],a[1]*b[1]), neg=a=>R(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),
 mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]),div=(a,b)=>R(a[0]*b[1],a[1]*b[0]),pow=(a,n)=>R(a[0]**BigInt(n),a[1]**BigInt(n)),
 le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a),ab=a=>R(abs(a[0]),a[1]);
 const zero=R(0n),one=R(1n),two=R(2n),max=(a,b)=>le(a,b)?b:a;
 const ck=(b,m)=>{if(!b)throw Error(m)};
 let fixtures=0,norm=0,cutoff=0,sharp=0,iteration=0,harmonic=0;
 for(let seed=1;seed<=120;seed++){
  const S=[...new Set([0,...Array.from({length:3+seed%13},(_,i)=>(seed*(i+3)*13+i*i*7)%89+1)])];
  for(const c of [R(BigInt(S[seed%S.length])),R(BigInt(seed%19-9),2n),R(-BigInt(seed%7+100))]){
   const y=R(BigInt(seed%17+1)),ds=S.map(n=>ab(sub(R(BigInt(n)),c)));
   let sigma=zero,eta=zero,W=[one];
   for(const d of ds){
    const beta=div(one,add(pow(y,2),pow(d,2))),alpha=mul(mul(two,y),beta),t=max(y,d);
    sigma=add(sigma,alpha);
    eta=add(eta,div(mul(two,t),add(pow(t,2),pow(d,2))));
    const P=Array.from({length:W.length+2},()=>zero);
    for(let j=0;j<W.length;j++){
     P[j]=add(P[j],W[j]);P[j+1]=add(P[j+1],mul(alpha,W[j]));P[j+2]=add(P[j+2],mul(beta,W[j]));
    }W=P;
   }
   ck(le(sigma,eta),"slope upper");fixtures++;
   for(const e of [one,R(1n,2n),R(1n,4n)]){
    const delta=mul(add(one,e),eta),r=div(sigma,delta);
    let f=1n,N=zero;
    for(let j=0;j<W.length;j++){
     if(j)f*=BigInt(j);
     N=add(N,div(ab(sub(mul(R(f),W[j]),pow(sigma,j))),pow(delta,j)));
    }
    N=add(N,div(pow(r,W.length),sub(one,r)));
    const small=mul(div(mul(R(3n),sigma),mul(y,pow(delta,2))),pow(div(one,sub(one,div(mul(add(one,div(e,two)),eta),delta))),3));
    const small2=div(mul(mul(R(24n),add(one,e)),sigma),mul(mul(pow(e,3),y),pow(eta,2)));
    ck(eq(small,small2),"small cutoff equality");
    ck(le(small,div(R(48n),mul(mul(pow(e,3),y),eta))),"small cutoff bound");
    const tail=div(mul(two,add(one,e)),mul(pow(e,3),mul(y,eta)));
    ck(le(tail,div(R(4n),mul(mul(pow(e,3),y),eta))),"large cutoff bound");cutoff+=3;
    ck(le(N,add(small,tail)),"exact norm split");
    ck(le(N,div(R(52n),mul(mul(pow(e,3),y),eta))),"exact norm near threshold");norm+=2;
    if(ds.every(d=>le(mul(two,y),d))){
     ck(le(div(sigma,mul(mul(two,y),pow(delta,2))),N),"sharp lower");sharp++;
    }
   }
  }
 }
 for(let a=1n;a<=10n;a++)for(let b=a+1n;b<=16n;b++)for(let m=0;m<=14;m++){
  const N=R(a,b),M=pow(div(one,N),m);
  ck(eq(mul(pow(N,m),M),one),"transport equality");
  ck(le(one,mul(pow(N,m),add(M,R(1n,7n)))),"transport slack");iteration+=2;
 }
 for(let d=1n;d<=20n;d++)for(let n=1n;n<=d;n++)for(let k=0n;k<=30n;k++){
  const x=R(n,d),H=R(k,3n),a=pow(x,2);
  if(le(sub(one,pow(a,2)),mul(mul(R(4n),H),a))){
   ck(le(add(mul(R(4n),pow(H,2)),one),pow(add(a,mul(two,H)),2)),"square density floor");harmonic++;
  }
 }
 return {fixtures,norm,cutoff,sharp,iteration,harmonic};
}
console.log(JSON.stringify(replay()));
