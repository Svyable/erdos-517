'use strict';
function replay(){
const assert=(p,m)=>{if(!p)throw Error(m)};
const abs=x=>x<0n?-x:x;
const gcd=(a,b)=>b===0n?abs(a):gcd(b,a%b);
const lcm=(a,b)=>a/gcd(a,b)*b;
const N=18;
const L=Array.from({length:N},(_,i)=>BigInt((i+1).toString(2).length));
const den=L.reduce((q,l,i)=>lcm(q,BigInt(i+1)*l),1n);
const D=L.map((l,i)=>2n**(BigInt(i+1)*l));
const U=[0n];for(let i=0;i<N;i++)U.push(U[i]+den/(BigInt(i+1)*L[i]));
const C=[0n];for(let i=1;i<N;i++)C.push(C[i-1]-(D[i]-D[i-1])*U[i]);
const hidden=[];
for(let i=0;i<N-1;i++){
 const a=D[i],b=D[i+1];
 for(const n of new Set([a+1n,(a+b)/2n,b-1n]))if(a<n&&n<b)
  hidden.push([n,C[i+1]+(b-n)*U[i]-den]);
}
let anchors=0,tail=0,hiddenChecks=0,endpoint=0,weighted=0,mean=0,dispersion=0,exp=0;
for(let i=0;i<N-1;i++)for(let v=0n;v<8n;v++){
 const t=8n*U[i]+v*(U[i+1]-U[i]);
 const line=(c,n)=>8n*c+t*n;
 for(let k=0;k<N;k++){
  assert(line(C[k],D[k])<=line(C[i],D[i]),"anchor envelope");
  anchors++;
  if(k>i){assert(line(C[k],D[k])<=line(C[i+1],D[i+1]),"next anchor");tail++}
 }
 for(const [n,c] of hidden){
  assert(line(c,n)<line(C[i],D[i]),"hidden");
  hiddenChecks++;
  if(n>D[i]){assert(line(c,n)<line(C[i+1],D[i+1]),"hidden tail");tail++}
 }
}
for(let seed=1;seed<=150;seed++){
 const S=Array.from({length:25},(_,n)=>n).filter(n=>n===0||(n+seed)%5!==0);
 const c=n=>BigInt((seed*(n+1)*13+n*n*7)%97-n*n);
 const maxAt=t=>S.reduce((a,b)=>c(b)+BigInt(b)*t>=c(a)+BigInt(a)*t?b:a);
 const u=BigInt(seed%17),h=BigInt(1+seed%5);
 const d=maxAt(u),lo=maxAt(u-h),hi=maxAt(u+h);
 const val=(n,t)=>c(n)+BigInt(n)*t;
 assert(lo<=d&&d<=hi,"monotone");
 for(const n of S){
  const x=val(n,u)-val(d,u);
  if(n>d)assert(x<=h*BigInt(hi-d)-h*BigInt(n-d),"right endpoint");
  if(n<d)assert(x<=h*BigInt(d-lo)-h*BigInt(d-n),"left endpoint");
  endpoint++;
 }
}
// Finite geometric majorants at a rational q in (0,1).
for(let a=1n;a<=9n;a++)for(let b=a+1n;b<=a+7n;b++)for(let g=1;g<=12;g++){
 let num=0n;const M=g+15;
 for(let n=g;n<=M;n++)if((n+g)%3!==0)num+=a**BigInt(n)*b**BigInt(M-n);
 assert((b-a)*num<=a**BigInt(g)*b**BigInt(M-g+1),"weighted gap");
 weighted++;
}
// Width cancellation and dispersion: all integer/rational cross-products.
for(let a=1n;a<=6n;a++)for(let d=0n;d<=12n;d++)for(let D0=0n;D0<=4n;D0++)for(let C0=1n;C0<=3n;C0++){
 const L0=(d>D0?(d-D0+C0-1n)/C0:0n);
 const v=a*(d-D0)>0n?a*(d-D0):0n;
 assert(v-(d-D0)*a>=0n&&v<=a*C0*L0,"mean hypotheses");
 assert(d-D0<=C0*L0,"width");mean++;
 const h=2n,uu=1n,del=L0>uu?(L0-uu+h-1n)/h:0n;
 assert(d-D0<=C0*(h*del+uu),"dispersion");dispersion++;
}
// exp(z^m): exact coefficient comparison at r^m=k+1/2.
for(let k=1;k<=80;k++){
 const nmax=k+12;let fact=1n;const vals=[];
 for(let n=0;n<=nmax;n++){if(n>0)fact*=BigInt(n);vals.push([(2n*BigInt(k)+1n)**BigInt(n),2n**BigInt(n)*fact]);}
 for(let n=0;n<=nmax;n++){assert(vals[n][0]*vals[k][1]<=vals[k][0]*vals[n][1],"exp max");exp++}
}
return {anchors,tail,hiddenChecks,endpoint,weighted,mean,dispersion,exp};
}
console.log(JSON.stringify(replay()));
