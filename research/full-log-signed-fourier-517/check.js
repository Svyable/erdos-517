"use strict";
console.log((function check(){
  const A=(condition,label)=>{if(!condition)throw Error(label)};
  const sum=x=>x.reduce((a,b)=>a+b,0n);
  const sq=x=>x*x;
  const norm=M=>sum(M.flat().map(sq));
  const mat=(x,f)=>Array.from({length:x},(_,i)=>f(i));
  const mul=(M,F)=>mat(M.length,i=>mat(F[0].length,j=>sum(M[i].map((v,k)=>v*F[k][j]))));
  const trPair=(F,M,G)=>sum(F.map((row,i)=>sum(row.map((v,j)=>v*sum(M[i].map((x,k)=>x*G[k][j]))))));
  const perms=xs=>xs.length?xs.flatMap((v,i)=>perms(xs.filter((_,j)=>i!==j)).map(p=>[v,...p])):[[]];
  const mod=n=>(n%4+4)%4;
  const counts={frames:0,retained:0,cross:0,tail:0,incidence:0,harmonic:0};
  const patterns=[[0n,5n,3n,4n],[3n,4n,4n,-3n],[4n,-3n,5n,0n]];
  for(const p of perms([0,1,2,3]))for(const [a,b,c,d] of patterns){
    const F=mat(4,i=>[0n,0n]);F[p[0]][0]=a;F[p[1]][0]=b;F[p[2]][1]=c;F[p[3]][1]=d;
    A(norm(F)===50n,"frame total");A(sum(F.map(r=>r[0]*r[1]))===0n,"orthogonal");A(sum(F.map(r=>sq(r[0])))===25n,"norm");counts.frames++;
    for(let mask=0;mask<16;mask++){
      const R=mat(4,i=>!!(mask&(1<<i)));
      const T=F.map((r,i)=>r.map(v=>R[i]?v:0n)),V=F.map((r,i)=>r.map(v=>R[i]?0n:v));
      const eT=norm(T),eV=norm(V);
      for(let a0=-1;a0<=1;a0++)for(let a1=-1;a1<=1;a1++){
        const x0=BigInt(a0),x1=BigInt(a1),x2=-x0-2n*x1;
        const x=[x0+x2+2n*x1,x0-x2,x0+x2-2n*x1,x0-x2]; // 4 times Fourier coefficients
        const X=mat(4,i=>mat(4,j=>x[mod(i-j)]));
        const XT=mul(X,T),XV=mul(X,V);
        for(let p0=0;p0<4;p0++)for(const p1 of [p0,mod(p0+1)]){
          // psi=(e^(ip0 theta)+e^(ip1 theta))/2, Z scaled by 8
          const z=mat(4,n=>x[mod(n-p0)]+x[mod(n-p1)]);
          const Z=mat(4,i=>mat(4,j=>z[mod(i-j)]));
          const off=mat(4,i=>mat(4,j=>i!==j&&R[i]&&R[j]?sq(Z[i][j]):0n));
          const D=trPair(T,Z,T)-z[0]*eT;
          A(sq(D)<=25n*eT*sum(off.flat()),"retained Fourier trace");counts.retained++;
          const C1=trPair(T,Z,V),C2=trPair(V,Z,T);
          for(const C of [C1,C2]){
            A(sq(C)<=4n*eT*norm(XV),"cross via V");
            A(sq(C)<=4n*eV*norm(XT),"cross via A");counts.cross+=2;
          }
          const C3=trPair(V,Z,V);
          A(sq(C3)<=4n*eV*norm(XV),"tail");counts.tail++;
          A(trPair(F,Z,F)===trPair(T,Z,T)+C1+C2+C3,"exact split");
        }
      }
    }
  }
  for(let mask=1;mask<64;mask++){
    const U=Array.from({length:6},(_,i)=>i).filter(i=>mask&(1<<i));
    const ds=U.flatMap(i=>U.filter(j=>j!==i).map(j=>i-j));
    for(let p=-5;p<=5;p++){
      const m=d=>BigInt(ds.filter(v=>v===d).length);
      const h=n=>n===p||n===-p?3n:0n;
      if(p!==0){A(sum(ds.map(d=>sq(h(d))))===18n*m(p),"unmodulated harmonic");A(sum(ds.map(d=>sq(h(p+d))))===9n*m(2*p),"shifted harmonic");counts.harmonic+=2;}
    }
    const x=n=>Math.abs(n)<=8?BigInt((n*n+2*n+3)%7):0n;
    for(let lo=-3;lo<=3;lo++)for(let hi=lo;hi<=3;hi++){
      const I=Array.from({length:hi-lo+1},(_,i)=>lo+i);
      const lhs=sum(I.flatMap(p=>ds.map(d=>sq(x(p+d)))));
      const rhs=sum(Array.from({length:17},(_,i)=>i-8).map(n=>sq(x(n))*BigInt(ds.filter(d=>I.includes(n-d)).length)));
      A(lhs===rhs,"band incidence");counts.incidence++;
    }
  }
  return counts;
})());
