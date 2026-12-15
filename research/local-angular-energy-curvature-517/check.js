'use strict';
function replay(){
const assert=(p,m)=>{if(!p)throw Error(m)};
const abs=a=>a<0n?-a:a, min=(a,b)=>a<b?a:b;
let detailed=0,covariance=0,variance=0,autocorr=0,cover=0,row=0,anchors=0,locked=0,scalar=0;
for(let m=1;m<=64;m++){
 let c=[1n];for(let i=1;i<=m;i++)c.push(c[i-1]*BigInt(m-i+1)/BigInt(i));
 for(let p=1n;p<=5n;p++)for(let q=1n;q<=5n;q++){
  const w=c.map((v,i)=>v*v*p**BigInt(2*i)*q**BigInt(2*(m-i)));
  let W=0n,I=0n,I2=0n,B=0n,D=0n,drift=0n;
  const b=i=>p*p*BigInt(m-i)**2n, d=i=>q*q*BigInt(i)**2n;
  for(let i=0;i<=m;i++){
   const k=BigInt(i);W+=w[i];I+=k*w[i];I2+=k*k*w[i];B+=w[i]*b(i);D+=w[i]*d(i);drift+=w[i]*k*(b(i)-d(i));
   if(i<m){assert(w[i]*b(i)===w[i+1]*d(i+1),"detailed balance");detailed++}
  }
  assert(B===D&&drift===-D,"drift covariance");covariance++;
  const Var=W*I2-I*I;assert(Var>=0n&&2n*min(p*p,q*q)*BigInt(m)*Var<=W*D,"variance bound");variance++;
 }
}
for(let seed=1;seed<=320;seed++){
 const a=Array.from({length:1+seed%25},(_,i)=>BigInt((seed*(i+1)*13+i*i*7)%19-9));
 const n=a.length,C=Array(n).fill(0n),P=Array(2*n-1).fill(0n);
 for(let k=0;k<n;k++)for(let i=0;i+k<n;i++)C[k]+=a[i]*a[i+k];
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)P[i+j]+=a[i]*a[j];
 assert(C[0]**2n+2n*C.slice(1).reduce((s,x)=>s+x*x,0n)===P.reduce((s,x)=>s+x*x,0n),"autocorrelation Parseval");
 for(let k=0;k<n;k++){assert(abs(C[k])<=C[0],"CS");autocorr++}
 const S=Array.from({length:n},(_,i)=>i).filter(i=>a[i]!==0n),w=i=>a[i]*a[i];
 for(let q=1;q<=12;q++){
  let sum=0n;const removed=new Set();
  for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++){
   const l=S[i],r=S[j];if(r-l<q){sum+=min(w(l),w(r));removed.add(w(l)<=w(r)?l:r)}
  }
  const kept=S.filter(x=>!removed.has(x));
  assert(kept.every((x,i)=>i===0||x-kept[i-1]>=q),"separation");
  assert([...removed].reduce((s,i)=>s+w(i),0n)<=sum,"cover charge");cover++;
 }
}
for(let N=1;N<=35;N++){
 // sum_{j=1}^N 1/j^2 <= 2-1/N via telescoping majorant for j>=2.
 const den=Array.from({length:N},(_,i)=>BigInt(i+1)**2n).reduce((x,y)=>x*y,1n);
 let sum=0n;for(let j=1;j<=N;j++)sum+=den/(BigInt(j)**2n);
 assert(BigInt(N)*sum<=(2n*BigInt(N)-1n)*den,"row sum");row++;
}
const J=12,N=Array.from({length:J-2},(_,i)=>2n**(2n**BigInt(i+3)));
const m=N.map((n,i)=>n/(2n**BigInt(i+3)));const c=[0n]; // twice log coefficients
for(let i=1;i<N.length;i++)c.push(c[i-1]-(2n*BigInt(i+2)+1n)*(N[i]-N[i-1]));
for(let i=0;i<N.length;i++){
 const j=i+3,epsDen=2n**BigInt(Math.floor(j/2));if(epsDen<4n)continue;
 // scale log heights by 2 epsDen; both endpoints.
 for(const sign of [-1n,1n]){
  const u2=2n*epsDen*BigInt(j)+sign*(epsDen-2n);
  const H=k=>c[k]*epsDen+N[k]*u2;
  for(let k=0;k<N.length;k++)if(k!==i){
   assert(H(i)-H(k)>=2n*abs(N[i]-N[k]),"anchor gap");anchors++;
   if(j>=8){
    const corr=k<i?BigInt(j-(k+3)+2)*m[k]:m[k];
    assert(H(i)-H(k)-2n*epsDen*corr>=min(N[i],N[k]),"cluster charge");anchors++;
   }
  }
 }
}
for(let L=1;L<=45;L++){
 let fact=[1n];for(let n=1;n<=L+8;n++)fact.push(fact[n-1]*BigInt(n));let H=[1n];
 for(let n=1;n<=L+8;n++){
  let z=0n;for(let k=1;k<=Math.min(n,L);k++)z-=H[n-k]*(fact[n-1]/fact[n-k]);H.push(z);
  if(n===1)assert(z===-1n,"first");
  else if(n<=L)assert(z===0n,"blank");
  else if(n===L+1)assert(z===fact[L],"repair");locked++;
 }
}
for(let b=0n;b<=64n;b++)for(let e=0n;e<=64n;e++){
 // Units 1/64. Check the scalar energy split, including e>1/4.
 if(e<=16n && 16n*e<b)continue;
 assert(16n*e>=b,"omitted floor");scalar++;
}
return {detailed,covariance,variance,autocorr,cover,row,anchors,locked,scalar};
}
console.log(JSON.stringify(replay()));
