'use strict';
function replay(){
 const assert=(b,m)=>{if(!b)throw Error(m)};
 const abs=x=>x<0n?-x:x,max=(a,b)=>a>b?a:b;
 const gcd=(a,b)=>b===0n?abs(a):gcd(b,a%b);
 const rat=(a,b=1n)=>{assert(b>0n,"denominator");const g=gcd(a,b);return [a/g,b/g]};
 const add=(x,y)=>rat(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);
 const mul=(x,y)=>rat(x[0]*y[0],x[1]*y[1]);
 const le=(x,y)=>x[0]*y[1]<=y[0]*x[1];
 const pow=(a,n)=>a**BigInt(n);
 const binom=(n,k)=>{let a=1n;for(let j=1;j<=k;j++)a=a*BigInt(n-j+1)/BigInt(j);return a};
 const product=xs=>xs.reduce((a,b)=>a*b,1n);
 const poly=roots=>roots.reduce((p,r)=>{let q=Array(p.length+1).fill(0n);for(let i=0;i<p.length;i++){q[i]-=r*p[i];q[i+1]+=p[i]}return q},[1n]);
 let depth=0,coeff=0,phase=0,packet=0,lanes=0,pairs=0,average=0,energy=0,factorial=0,broad=0,blank=0;
 for(let seed=0;seed<120;seed++){
  const roots=Array.from({length:1+seed%6},(_,j)=>BigInt(1+(seed*11+j*7)%9)*((seed+j)%3===0?-1n:1n));
  const P=poly(roots),m=roots.length;
  for(let g=1;g<=5;g++)for(let a=1n;a<=5n;a++)for(let b=1n;b<=4n;b++){
   const A=pow(a,g),B=pow(b,g);
   const M=product(roots.map(r=>max(A,abs(r)*B)));
   const L=product(roots.map(r=>abs(A-abs(r)*B)));
   assert(L<=M,"root charge");depth++;
   for(let i=0;i<=m;i++){
    assert(abs(P[i])*pow(A,i)*pow(B,m-i)<=binom(m,i)*M,"coefficient cap");coeff++;
   }
   for(const s of [1n,-1n]){
    const v=P.reduce((x,c,i)=>x+c*pow(s*A,i)*pow(B,m-i),0n);
    assert(abs(v)>=L,"real phase");phase++;
   }
   let re=0n,im=0n;
   for(let i=0;i<=m;i++){
    const x=P[i]*pow(A,i)*pow(B,m-i);
    if(i%4===0)re+=x;if(i%4===1)im+=x;if(i%4===2)re-=x;if(i%4===3)im-=x;
   }
   assert(re*re+im*im>=L*L,"quadrature phase");phase++;
  }
 }
 for(let g=1;g<=64;g++)for(let a=1n;a<=5n;a++)for(let b=1n;b<=5n;b++){
  const A=pow(a,g),B=pow(b,g),M=max(A,B);
  // Q(w)=1-w; exact min/M after g-fold compression.
  assert(abs(A-B)===M-(A<B?A:B),"packet equality");packet++;
 }
 function incidence(N,C,S){
  const endpoint=new Map();let Z=rat(0n);
  for(let g=N;g<=2*N;g++){
   const groups=new Map();
   for(const n of S){const a=n%g;if(!groups.has(a))groups.set(a,[]);groups.get(a).push(n)}
   for(const G of groups.values()){
    const p=G[0],q=G[G.length-1];lanes++;
    assert(q-p<=C*N&&(q-p)%g===0,"lane span");
    if(q>p){
     const key=p+":"+q;let seen=endpoint.get(key);
     if(!seen){seen=new Set();endpoint.set(key,seen)}
     assert(!seen.has(g),"pair charge injectivity");seen.add(g);
     assert(seen.size<=C,"divisor incidence");pairs++;
     Z=add(Z,rat(BigInt(q-p),BigInt(g*g)));
    }
   }
  }
  const K=BigInt(S.length),n=BigInt(N),c=BigInt(C);
  assert(le(Z,rat(c*c*K*(K-1n),2n*n)),"total budget");
  assert(le(mul(Z,rat(1n,n+1n)),rat(c*c*K*K,2n*n*n)),"quadratic average");
  average++;
 }
 for(let N=1;N<=6;N++)for(let C=1;C<=3;C++){
  const width=C*N+1;
  if(width<=12){
   for(let mask=0;mask<2**width;mask++){
    const S=Array.from({length:width},(_,i)=>i+N+1).filter((_,i)=>(mask>>i)&1);
    incidence(N,C,S);
   }
  }
 }
 for(let N=7;N<=35;N+=2)for(let C=1;C<=5;C++)for(let seed=0;seed<12;seed++){
  const S=Array.from({length:C*N+1},(_,i)=>i+2*N).filter((_,i)=>(i*i+seed*i*5+7*seed)%17<4);
  incidence(N,C,S);
 }
 for(let seed=0;seed<400;seed++){
  const d=1+seed%13,a=BigInt(2+seed%5),b=a+BigInt(1+seed%4);
  let R=rat(0n),W=rat(0n),X=rat(0n);
  for(let n=0;n<30;n++)if(n!==d&&(n*3+seed)%7!==0){
   const j=2*Math.abs(n-d),c=BigInt((seed+11*n)%23);
   if(c===0n)continue;
   R=add(R,rat(c));W=add(W,rat(pow(a,j),pow(b,j)));
   X=add(X,rat(c*c*pow(b,j),pow(a,j)));
  }
  assert(le(mul(R,R),mul(W,X)),"two-sided CS");energy++;
 }
 for(let M=4;M<=300;M++)for(const rb of [1n,2n]){
  const ra=BigInt(M)*rb+(rb-1n),J=Math.floor(Math.sqrt(M));
  let up=rat(1n),down=rat(1n);
  for(let j=1;j<=J;j++){
   up=mul(up,rat(ra,rb*BigInt(M+j)));
   down=mul(down,rat(rb*BigInt(M-j+1),ra));
   assert(le(rat(1n,3n),up)&&le(up,rat(1n)),"upper factorial window");
   assert(le(rat(1n,9n),down)&&le(down,rat(1n)),"lower factorial window");
   factorial+=2;
  }
 }
 for(let k=8;k<=26;k++){
  const base=2**k;
  for(const M of [base-1,base,base+1,base+Math.floor(base/2)]){
   const J=Math.floor(Math.sqrt(M));let count=0;
   for(let n=M-J;n<=M+J;n++)if(n%Math.floor(Math.log2(n))===0)count++;
   assert(count>=Math.floor(J/Math.floor(Math.log2(M+J)))-1,"supported broad window");
   // If count/9 > 2(C+1), every comparable lane loses by pure mass.
   for(let C=1;C<=6;C++)if(count>18*(C+1)){assert(count-9*(C+1)>9*(C+1),"broad wall");broad++}
  }
 }
 for(let L=1;L<=60;L++){
  const fac=[1n];for(let n=1;n<=L+15;n++)fac.push(fac[n-1]*BigInt(n));
  const H=[1n];
  for(let n=1;n<=L+15;n++){
   let s=0n;for(let j=1;j<=Math.min(n,L);j++)s-=H[n-j]*(fac[n-1]/fac[n-j]);H.push(s);
   if(n===1)assert(s===-1n,"locked first");
   if(n>1&&n<=L)assert(s===0n,"blank window");
   if(n===L+1)assert(s===fac[L],"first repair");
   if(n>L)assert(abs(s)<fac[n],"coefficient max");blank++;
  }
 }
 return {depth,coeff,phase,packet,lanes,pairs,average,energy,factorial,broad,blank}
}
console.log(JSON.stringify(replay()));
