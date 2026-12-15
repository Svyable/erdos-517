'use strict';
function replay(){
 const A=(x)=>{if(!x)throw Error("failed")};
 const abs=x=>x<0n?-x:x;
 const gcd=(a,b)=>b===0n?abs(a):gcd(b,a%b);
 const R=(a,b=1n)=>{if(!b)throw Error("zero");if(b<0n){a=-a;b=-b}const g=gcd(a,b);return[a/g,b/g]};
 const add=(a,b)=>R(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
 const neg=a=>R(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]),div=(a,b)=>R(a[0]*b[1],a[1]*b[0]);
 const pow=(a,n)=>n<0?R(a[1]**BigInt(-n),a[0]**BigInt(-n)):R(a[0]**BigInt(n),a[1]**BigInt(n));
 const le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a);
 const one=R(1n),zero=R(0n);
 const sc=a=>{let prev=0,n=0;for(let x of a){const s=x<0n?-1:x>0n?1:0;if(s){if(prev&&s!==prev)n++;prev=s}}return n};
 let signs=0,multiple=0,weights=0,roots=0,reciprocal=0,locks=0,interpolation=0,highLag=0;
 for(let n=2;n<=9;n++)for(let mask=0;mask<(1<<n);mask++){
  const x=Array.from({length:n},(_,i)=>BigInt((mask>>i&1)?i+1:-i-1));
  for(let c of [1n,2n,5n]){
   const y=x.slice(1).map((a,i)=>a-c*x[i]);A(sc(y)>=sc(x)-1);signs++;
  }
  let y=x;
  for(let k=1;k<n;k++){y=y.slice(1).map((a,i)=>a-BigInt(k+1)*y[i]);A(sc(y)>=sc(x)-k);multiple++;}
 }
 for(let seed=1;seed<=90;seed++){
  const d=2+seed%13,S=Array.from({length:d},(_,i)=>i).filter(i=>(seed+i*i)%4!==0);
  for(const q of [R(1n,2n),R(4n,5n),R(19n,20n)]){
   const w=n=>S.reduce((p,s)=>mul(p,div(sub(one,pow(q,n-s)),sub(one,pow(q,d-s)))),one);
   const cap=S.reduce((p,s)=>div(p,sub(one,pow(q,d-s))),one);
   for(const s of S){A(eq(w(s),zero));roots++;}
   for(const j of [0,1,2,7,30,100]){
    const v=w(d+j),eu=S.reduce((p,s)=>mul(p,R(BigInt(d+j-s),BigInt(d-s))),one);
    A(le(one,v)&&le(v,cap)&&le(v,eu));weights++;
   }
  }
 }
 // Exp recurrence with stabilized finite logarithm jets; check reciprocal convolution.
 const expSeries=(g,N,sgn=1n)=>{const a=[one];for(let n=1;n<=N;n++){let s=zero;for(let m=1;m<=n;m++)s=add(s,mul(mul(R(sgn*BigInt(m)),g[m]||zero),a[n-m]));a.push(div(s,R(BigInt(n))))}return a};
 const logSeries=(a,N)=>{const g=[zero];for(let n=1;n<=N;n++){let s=mul(R(BigInt(n)),a[n]||zero);for(let m=1;m<n;m++)s=sub(s,mul(mul(R(BigInt(m)),g[m]),a[n-m]||zero));g.push(div(s,R(BigInt(n))))}return g};
 for(let seed=1;seed<=60;seed++){
  const N=12, q=R(BigInt(seed%4+1),5n),g=[zero,...Array.from({length:4},(_,i)=>R(BigInt((seed+i*3)%9-4),BigInt(i+2)))];
  const a=expSeries(g,N);const l=logSeries(a,N);
  for(let i=1;i<=N;i++){A(eq(l[i],g[i]||zero));locks++}
  const h=l.map((x,i)=>mul(x,div(sub(one,pow(q,i)),R(2n))));
  const u=expSeries(h,N),v=expSeries(h,N,-1n);
  for(let n=0;n<=N;n++){let s=zero;for(let j=0;j<=n;j++)s=add(s,mul(u[j],v[n-j]));A(eq(s,n===0?one:zero));reciprocal++}
  // actual blank windows, exp truncated log of 1-z^m.
  const m=seed%4+1,M=4*m,tt=[one,...Array.from({length:M},(_,i)=>i+1===m?neg(one):zero)];
  const f=expSeries(logSeries(tt,M),M);
  for(let n=0;n<=M;n++){A(eq(f[n],tt[n]));locks++}
 }
 for(let n=2;n<=9;n++){
  const nodes=Array.from({length:n},(_,i)=>R(BigInt(i+3)));
  const N=n+5;
  const L=(i,z)=>nodes.reduce((a,b,j)=>j===i?a:mul(a,div(sub(z,b),sub(nodes[i],b))),one);
  for(let j=0;j<n;j++){let v=zero;for(let i=0;i<n;i++){const b=R(BigInt(i*i+1));v=add(v,mul(mul(b,pow(div(nodes[j],nodes[i]),N)),L(i,nodes[j])))}A(eq(v,R(BigInt(j*j+1))));interpolation++}
 }
 for(let J=128;J<=2048;J*=2){
  const q=R(1n,2n),b=R(1n,128n);
  const s=mul(b,div(sub(one,pow(q,J+1)),sub(one,q))),e=mul(b,R(BigInt(J+1)));
  A(le(s,R(1n,64n))&&le(one,e));highLag++;
 }
 return {signs,multiple,weights,roots,reciprocal,locks,interpolation,highLag}
}
console.log(JSON.stringify(replay()));
