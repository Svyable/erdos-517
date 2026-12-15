'use strict';
function replay(){
 const abs=x=>x<0n?-x:x;
 const norm=z=>z[0]*z[0]+z[1]*z[1];
 const plus=(a,b)=>[a[0]+b[0],a[1]+b[1]];
 const times=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
 const conj=z=>[z[0],-z[1]];
 const scale=(z,k)=>[z[0]*k,z[1]*k];
 const units=[[1n,0n],[0n,1n],[-1n,0n],[0n,-1n]];
 const check=(b,s)=>{if(!b)throw Error(s)};
 let pairs=0,grams=0,envelopes=0,variance=0,normalization=0,shape=0,locks=0,mask=0,recovery=0;
 for(let seed=1;seed<=240;seed++){
  const d=1+seed%17,N=d*(1+seed%9)+seed%5;
  const S=Array.from({length:N+1},(_,n)=>n).filter(n=>n===0||(n*seed+n*n*7+13)%19<1+seed%13);
  const b=S.map(n=>scale(units[(n+seed)%4],BigInt(1+(n*17+seed*3)%11)));
  const u=S.map(n=>2n**BigInt(Math.floor(n/d)));
  const mag=b.map(z=>abs(z[0])+abs(z[1]));
  let dn=0n,dd=1n;
  for(let k=d-1;k<=Math.max(N,d-1);k++){
   const a=BigInt(S.filter(n=>n<=k).length),c=BigInt(k+1);
   if(a*dd>dn*c){dn=a;dd=c;}
  }
  const outer=S.reduce((s,n,i)=>s+norm(b[i])*u[i]**4n,0n);
  const l1=S.reduce((s,n,i)=>s+mag[i]*u[i],0n);
  check(l1*l1*dd<=4n*dn*BigInt(d)*outer,"pointwise envelope");envelopes++;
  const J=Array(d+1).fill(0n);
  for(let i=0;i<S.length;i++)for(let k=0;k<S.length;k++)if(i!==k){
   const j=Math.floor(S[i]/d),l=Math.floor(S[k]/d),diff=Math.abs(S[i]-S[k]);
   let count=0;
   for(let q=d;q<=2*d;q++)if(diff%q===0){J[q-d]+=mag[i]*mag[k]*u[i]*u[k];count++;}
   check(count<=j+l+1&&j+l+1<=(j+1)*(l+1),"block divisor incidence");pairs++;
  }
  check(J.reduce((s,v)=>s+v,0n)*dd<=52n*dn*BigInt(d)*outer,"global envelope");envelopes++;
  for(let k=0;k<3;k++){
   const f=S.map((n,i)=>scale(units[(n+seed+k)%4],BigInt((n+3*k)%3+1)*u[i]/3n));
   const g=S.map((n,i)=>scale(units[(2*n+seed+k)%4],BigInt((2*n+k)%4+1)*u[i]/4n));
   const x=b.map((z,i)=>times(z,f[i])),y=b.map((z,i)=>times(z,g[i]));
   const diag=x.reduce((s,z,i)=>plus(s,times(z,conj(y[i]))),[0n,0n]);
   for(let q=d;q<=2*d;q++){
    const X=Array.from({length:q},()=>[0n,0n]),Y=Array.from({length:q},()=>[0n,0n]);
    for(let i=0;i<S.length;i++){const j=S[i]%q;X[j]=plus(X[j],x[i]);Y[j]=plus(Y[j],y[i]);}
    const cyclic=X.reduce((s,z,i)=>plus(s,times(z,conj(Y[i]))),[0n,0n]);
    const err=plus(cyclic,scale(diag,-1n));
    check(norm(err)<=J[q-d]**2n,"cross Gram error");grams++;
   }
  }
  const w=b.map(norm),E=w.reduce((s,v)=>s+v,0n),D=BigInt(N+1);
  const a=S.map(n=>D-BigInt(n)),M=a.reduce((s,v,i)=>s+w[i]*v,0n),T=a.reduce((s,v,i)=>s+w[i]*v*v,0n);
  let P=0n;
  for(let i=0;i<S.length;i++)for(let k=i+1;k<S.length;k++)P+=w[i]*w[k]*(a[i]-a[k])**2n;
  check(E*T-M*M===P&&P>=0n,"variance identity");variance++;
  const left=S.map((n,i)=>n<=Math.floor(N/3)?i:-1).filter(i=>i>=0),right=S.map((n,i)=>n>=Math.ceil(2*N/3)?i:-1).filter(i=>i>=0);
  if(left.length&&right.length&&N>0){
    const u0=left.reduce((s,i)=>s+w[i],0n),v0=right.reduce((s,i)=>s+w[i],0n);
    const gap=BigInt(Math.ceil(2*N/3)-Math.floor(N/3));
    check(P>=u0*v0*gap*gap,"cross rectangles");variance++;
  }
 }
 // Rational scalar normalization and count: eps=e/20, B=B/1; a,b,h units 1/20.
 for(let e=0n;e<8n;e++)for(let B=1n;B<=5n;B++)for(let hh=-20n*B;hh<=20n*B;hh+=7n)
 for(let db=-e;db<=e;db++)for(const da of [-e,0n,e]){
  const den=20n+db,a=hh+da;
  // |a/den-hh/20| <= (e/20)(1+B)/(1-e/20)
  check(abs(20n*a-hh*den)*(20n-e)<=20n*den*e*(1n+B),"ratio normalization");normalization++;
 }
 for(let seed=1;seed<=600;seed++){
  const q=1+seed%23;
  const w=Array.from({length:q},(_,i)=>BigInt(1+(seed*3+i*11)%17));
  const Q=w.map((_,i)=>BigInt((seed+i*i+7*i)%33)); // Q/16 in [0,2]
  const W=w.reduce((s,v)=>s+v,0n),M=w.reduce((s,v,i)=>s+v*Q[i],0n);
  for(let v=1n;v<=16n;v++)if(4n*M>=v*W){
   // mean >= (v/16)/4; threshold (v/16)/8
   const mass=w.reduce((s,x,i)=>s+(8n*Q[i]>=v?x:0n),0n);
   check(256n*mass>=v*W,"positive mass");shape++;
  }
 }
 const bin=(n,k)=>{let r=1n;for(let j=1;j<=k;j++)r=r*BigInt(n-j+1)/BigInt(j);return r;};
 const expJet=(g,K)=>{const a=Array(K+1).fill(0n);a[0]=1n;for(let n=0;n<K;n++)for(let j=0;j<=n;j++)a[n+1]+=bin(n,j)*(g[j+1]||0n)*a[n-j];return a;};
 const logJet=(a,K)=>{const g=Array(K+1).fill(0n);for(let n=0;n<K;n++){let s=a[n+1]||0n;for(let j=0;j<n;j++)s-=bin(n,j)*g[j+1]*(a[n-j]||0n);g[n+1]=s;}return g;};
 for(let seed=1;seed<=120;seed++){
  const L=1+seed%7,p=(2+seed%4)*(L+1),K=p*(1+seed%3)+L,J=K+5;
  const g=Array(J+1).fill(0n);g[1]=1n;for(let n=2;n<=Math.min(L,4);n++)g[n]=BigInt((seed+n*3)%5-2);
  const old=expJet(g,J),T=old.map((x,n)=>n<=L?x:0n),h=logJet(T,K);
  check(h.slice(1,L+1).every((x,i)=>x===g[i+1]),"old lock");locks++;
  const C=Array(K+1).fill(0n);C[p]=BigInt(seed%7+1);
  const H=h.map((x,n)=>x+C[n]),fresh=expJet(H,K),B=expJet(C,K);
  for(let n=0;n<=K;n++){
   let s=0n;for(let i=0;i<=n;i++)s+=bin(n,i)*T[i]*B[n-i];
   check(s===fresh[n],"jet product");locks++;
   if(n%p>L){check(fresh[n]===0n,"residue mask");mask++;}
  }
  const H2=H.concat(Array(J-K).fill(0n));
  for(let n=K+1;n<=J;n++){let a=expJet(H2,n);if(a[n]===0n)H2[n]+=1n;check(expJet(H2,n)[n]!==0n,"dense recovery");recovery++;}
  const final=expJet(H2,J);check(fresh.every((x,n)=>x===final[n]),"preserve sparse lock");locks++;
 }
 return {pairs,grams,envelopes,variance,normalization,shape,locks,mask,recovery};
}
console.log(JSON.stringify(replay()));
