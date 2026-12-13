"use strict";
function runChecks(){
  const need=(b,m)=>{if(!b)throw Error(m)};
  const abs=x=>x<0n?-x:x;
  const pow=(x,n)=>x**BigInt(n);
  function det(A){
    if(A.length===0)return 1n;
    return A[0].reduce((v,x,j)=>v+(j%2?-1n:1n)*x*det(A.slice(1).map(r=>r.filter((_,l)=>j!==l))),0n)
  }
  function polyAdd(a,b,sign=1n){return Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+sign*(b[i]||0n))}
  function polyMul(a,b,N){const c=Array(Math.min(N+1,a.length+b.length-1)).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length&&i+j<=N;j++)c[i+j]+=a[i]*b[j];return c}
  function pdet(A,N){
    if(!A.length)return [1n];
    return A[0].reduce((v,x,j)=>polyAdd(v,polyMul(x,pdet(A.slice(1).map(r=>r.filter((_,l)=>j!==l)),N),N),j%2?-1n:1n),[0n])
  }
  const prod=a=>a.reduce((x,y)=>x*y,1n);
  const sum=a=>a.reduce((x,y)=>x+y,0n);
  let stats={shiftVandermonde:0,leadingJet:0,exponentGap:0,cramerHadamard:0,negativeControl:0};
  for(let s=2;s<=4;s++)for(let g=1;g<=4;g++)for(let h=1;h<=3;h++)for(let x=2n;x<=4n;x++){
    const ns=Array.from({length:s},(_,j)=>g*j+h*j*(j-1)/2);
    const A=Array.from({length:s},(_,j)=>ns.map(n=>pow(x,j*n)));
    const v=prod(ns.flatMap((n,i)=>ns.slice(i+1).map(m=>pow(x,m)-pow(x,n))));
    need(det(A)===v&&v>0n,"exponential Vandermonde");stats.shiftVandermonde++;
    const os=[1n,-1n,2n,-2n].slice(0,s),D=det(os.map(z=>ns.map(n=>pow(z,n))));
    const cs=ns.map((_,i)=>i===0?1n:BigInt(i%2?-i:i));
    const tail=ns.at(-1)+2,L=ns.reduce((a,b)=>a+b,0);
    const F=Array.from({length:Math.max(tail,ns.at(-1))+1},(_,m)=>m===tail?7n:ns.includes(m)?cs[ns.indexOf(m)]:0n);
    const P=Array.from({length:s},(_,j)=>os.map(o=>F.map((c,m)=>c*pow(o*pow(x,j),m))));
    const coeff=pdet(P,L);
    need(coeff.slice(0,L).every(c=>c===0n),"lower degrees vanish");
    need((coeff[L]||0n)===prod(cs)*D*v,"exact leading determinant");
    if(D!==0n)stats.leadingJet++;else stats.negativeControl++;
  }
  for(let x=1n;x<=6n;x++)for(let i=0;i<=20;i++)for(let d=0;d<=20;d++){
    const z=pow(x,i+d)-pow(x,i);need(z>=BigInt(d)*(x-1n)*pow(x,i)&&z>=BigInt(d)*(x-1n),"geometric exponent gap");stats.exponentGap++;
  }
  for(let s=2;s<=4;s++)for(let seed=1;seed<=256;seed++){
    const M=Array.from({length:s},(_,i)=>Array.from({length:s},(_,j)=>BigInt(((seed*(i+3)*(j+5)+i*i*11+j*j*7+seed*seed*(i+j+1))%19)-9)));
    const w=Array.from({length:s},(_,j)=>BigInt((seed*(j+1)%9)-4));
    w[0]+=1n-sum(w);
    const y=M.map(row=>sum(row.map((x,j)=>x*w[j])));
    const d=det(M),nrm=Array.from({length:s},(_,j)=>sum(M.map(row=>row[j]*row[j])));
    const yn=sum(y.map(x=>x*x));
    const idx=w.findIndex(x=>BigInt(s)*abs(x)>=1n);
    need(idx>=0,"constant-preserving weight");
    for(let j=0;j<s;j++){
      const C=M.map((row,i)=>row.map((x,l)=>l===j?y[i]:x));
      const t=det(C);
      need(t===d*w[j],"Cramer exact");
      need(t*t<=yn*prod(nrm.filter((_,l)=>l!==j)),"replacement Hadamard");
      stats.cramerHadamard++;
    }
  }
  return stats;
}
console.log("PASS", JSON.stringify(runChecks()));
