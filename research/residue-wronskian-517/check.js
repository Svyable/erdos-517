"use strict";
function runChecks(){
  const assert=(x,m)=>{if(!x)throw Error(m)};
  function det(A){
    const n=A.length;if(n===0)return 1n;
    if(n===1)return A[0][0];
    let d=0n;for(let j=0;j<n;j++){if(!A[0][j])continue;const B=A.slice(1).map(r=>r.filter((_,k)=>k!==j));d+=(j%2?-1n:1n)*A[0][j]*det(B)}return d
  }
  const fall=(n,k)=>{let x=1n;for(let j=0;j<k;j++)x*=BigInt(n-j);return x};
  const factorial=k=>fall(k,k);
  function vand(n){let d=1n;for(let i=0;i<n.length;i++)for(let j=i+1;j<n.length;j++)d*=BigInt(n[j]-n[i]);return d}
  let stats={vandermonde:0,wronskian:0,cofactor:0,fourier:0,finiteDoubling:0,blankJet:0};
  // Exact determinant with polynomial entries, truncated to degree L.
  function add(a,b){return Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n))}
  function mul(a,b,L){const c=Array(Math.min(L+1,a.length+b.length-1)).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length&&i+j<=L;j++)c[i+j]+=a[i]*b[j];return c}
  function pd(A,L){if(A.length===1)return A[0][0];let s=[0n];for(let j=0;j<A.length;j++){const b=pd(A.slice(1).map(row=>row.filter((_,i)=>i!==j)),L);let term=mul(A[0][j],b,L);if(j%2)term=term.map(x=>-x);s=add(s,term)}return s}
  for(let q=2;q<=6;q++)for(let seed=0;seed<36;seed++){
    const n=Array.from({length:q},(_,b)=>b+q*((seed*7+b*13+b*b)%5));
    const a=n.map((_,i)=>BigInt(1+(seed+3*i)%7)*(i%2?-1n:1n));
    const D=det(Array.from({length:q},(_,k)=>n.map((v,j)=>fall(v,k)*a[j])));
    assert(D===vand(n)*a.reduce((x,y)=>x*y,1n),"falling factorial determinant");
    stats.vandermonde++;
    const v=n.reduce((x,y)=>x+y,0)-q*(q-1)/2;
    assert(v>=0,"order nonnegative");
    if(q<=4){
      const A=Array.from({length:q},(_,k)=>n.map((x,j)=>{
        const out=Array(v+1).fill(0n);
        for(const [deg,c] of [[x,a[j]],[x+q,BigInt(j+2)],[x+2*q,BigInt(seed+1)]]){
          if(deg>=k&&deg-k<=v)out[deg-k]+=fall(deg,k)*c;
        }return out
      }));
      const p=pd(A,v);assert(p.slice(0,v).every(x=>x===0n)&&p[v]===D,"actual polynomial Wronskian leading term");stats.wronskian++;
    }
  }
  for(let m=1;m<=5;m++)for(let seed=0;seed<80;seed++){
    const A=Array.from({length:m},(_,i)=>Array.from({length:m},(_,j)=>BigInt((i===j?9:0)+((seed+13*i+17*j+i*j)%7)-3)));
    const u=Array.from({length:m},(_,i)=>BigInt((i*7+seed)%11-5));
    const h=A.map(row=>row.reduce((s,x,j)=>s+x*u[j],0n)),D=det(A);
    if(D===0n)continue;
    for(let j=0;j<m;j++){
      assert(det(A.map((row,i)=>row.map((x,k)=>k===j?h[i]:x)))===D*u[j],"Cramer identity");stats.cofactor++;
    }
  }
  const mod=(x,p)=>((x%p)+p)%p;
  const pow=(a,n,p)=>{let s=1n;for(let i=0;i<n;i++)s=mod(s*a,p);return s};
  for(const [q,p0] of [[2,7],[3,7],[4,13],[5,31],[6,31],[7,29],[8,41]]){
    const p=BigInt(p0);for(let w=2n;w<p;w++){
      if(pow(w,q,p)!==1n||Array.from({length:q-1},(_,i)=>i+1).some(i=>pow(w,i,p)===1n))continue;
      const F=Array.from({length:q},(_,i)=>Array.from({length:q},(_,j)=>pow(w,i*j,p)));
      const Fc=Array.from({length:q},(_,i)=>Array.from({length:q},(_,j)=>pow(w,(q-(i*j)%q)%q,p)));
      const d=det(F),dc=det(Fc);
      assert(mod(d*dc,p)===pow(BigInt(q),q,p),"Fourier determinant square");
      for(let seed=0;seed<7;seed++){
        const n=Array.from({length:q},(_,b)=>b+q*((seed+b*3)%4));
        const A=Array.from({length:q},(_,k)=>Array.from({length:q},(_,j)=>mod(n.reduce((s,e,b)=>s+fall(e,k)*BigInt(b+1)*F[b][j],0n),p)));
        const expected=mod(vand(n)*n.reduce((s,_,b)=>s*BigInt(b+1),1n)*d,p);
        assert(mod(det(A),p)===expected,"rotation Wronskian leading factor mod prime");stats.fourier++;
      }
    }
  }
  for(let u0=1;u0<=24;u0++)for(let k=0;k<=24;k++){
    let u=BigInt(u0),s=0n;const den=BigInt(u0)*2n**BigInt(k);
    for(let i=0;i<k;i++){s+=den/u;u*=2n}
    assert(s*BigInt(u0)<2n*den,"finite doubling radius budget");stats.finiteDoubling++;
  }
  for(let q=3;q<=15;q++)for(let H=3;H<=15;H++){
    const n=Array.from({length:q},(_,b)=>b<2?b:q*H+b);
    const v=n.reduce((s,x)=>s+x,0)-q*(q-1)/2;
    assert(v===(q-2)*q*H,"blank first-representative order");stats.blankJet++;
  }
  return stats
}
console.log("PASS", JSON.stringify(runChecks()));
