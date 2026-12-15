'use strict';
function run() {
  const check = (b, why) => { if (!b) throw Error(why); };
  const zeros = (n,m) => Array.from({length:n},()=>Array(m).fill(0n));
  const eye = n => zeros(n,n).map((r,i)=>r.map((_,j)=>i===j?1n:0n));
  const transpose = a => a[0].map((_,j)=>a.map(r=>r[j]));
  const mul = (a,b) => { const bt=transpose(b); return a.map(r=>bt.map(c=>r.reduce((s,x,i)=>s+x*c[i],0n))); };
  const gcd = (a,b) => { a=a<0n?-a:a; b=b<0n?-b:b; while(b) [a,b]=[b,a%b]; return a; };
  const det = a => {
    if (!a.length) return 1n;
    return a[0].reduce((s,x,j)=>s+(j%2?-1n:1n)*x*det(a.slice(1).map(r=>r.filter((_,k)=>j!==k))),0n);
  };
  // Exact inertia by rational congruence, with positive rescaling of each Schur complement.
  const inertia = input => {
    let a=input.map(r=>r.slice()), neg=0,pos=0;
    while(a.length) {
      let n=a.length, i=a.findIndex((r,j)=>r[j]!==0n);
      if(i<0) {
        let pair=null;
        for(let j=0;j<n;j++) for(let k=j+1;k<n;k++) if(a[j][k]!==0n) pair=[j,k];
        if(!pair) return {neg,pos,zero:n};
        const [j,k]=pair;
        for(let l=0;l<n;l++) a[j][l]+=a[k][l];
        for(let l=0;l<n;l++) a[l][j]+=a[l][k];
        i=j;
      }
      [a[0],a[i]]=[a[i],a[0]];
      for(const r of a) [r[0],r[i]]=[r[i],r[0]];
      const p=a[0][0];
      check(p!==0n,"nonzero pivot");
      if(p<0n) neg++; else pos++;
      const b=a.slice(1).map((r,j)=>r.slice(1).map((x,k)=>p*p*x-p*r[0]*a[0][k+1]));
      const g=b.flat().reduce(gcd,0n)||1n;
      a=b.map(r=>r.map(x=>x/g));
    }
    return {neg,pos,zero:0};
  };
  let seed=5172026;
  const rand = n => { seed=(Math.imul(seed,1664525)+1013904223)>>>0; return seed%n; };
  const triples=[[3n,4n,5n],[5n,12n,13n],[7n,24n,25n],[8n,15n,17n],[20n,21n,29n],[15n,112n,113n]];
  const stats={frames:0,orthogonality:0,positiveContractions:0,thresholdCounts:0,determinantBounds:0,cancellationControls:0,cyclicControls:0};
  function fixture(N,D,K,den,anum,good,J) {
    const nt=transpose(N), d2=D*D, L=d2*den;
    const gr=mul(nt,N);
    for(let i=0;i<J;i++) for(let j=0;j<J;j++) {
      check(gr[i][j]===(i===j?d2:0n),"orthonormal frame"); stats.orthogonality++;
    }
    const proj=mul(K,K);
    for(let i=0;i<K.length;i++) for(let j=0;j<K.length;j++) {
      check(proj[i][j]===den*K[i][j],"arc projection");
      if(i<good&&j<good) check(K[i][j]===(i===j?anum:0n),"good scalar block");
    }
    let tau=0n;
    for(let i=good;i<N.length;i++) for(const x of N[i]) tau+=x*x;
    const M=mul(mul(nt,K),N);
    const complement=M.map((r,i)=>r.map((x,j)=>(i===j?L:0n)-x));
    check(inertia(M).neg===0&&inertia(complement).neg===0,"positive contraction"); stats.positiveContractions++;
    const threshold=M.map((r,i)=>r.map((x,j)=>4n*x-(i===j?anum*d2:0n)));
    const k=inertia(threshold).neg;
    check(BigInt(k)*anum*d2<=16n*tau*den,"threshold count"); stats.thresholdCounts++;
    const kmax=Number((16n*tau*den)/(anum*d2)>BigInt(J)?BigInt(J):(16n*tau*den)/(anum*d2));
    check(k<=kmax,"integer threshold cap");
    for(const [m,w] of [[1n,1n],[1n,2n],[1n,20n],[1n,1000000n],[2n,17n],[7n,999n]]) {
      const W=M.map((r,i)=>r.map((x,j)=>(w-m)*x+(i===j?m*L:0n)));
      const dw=det(W), bden=4n*den, bnum=(m*bden>w*anum?m*bden:w*anum);
      for(const q of [k,kmax]) {
        const pow=BigInt(J-q);
        check(dw*bden**pow>=L**BigInt(J)*m**BigInt(q)*bnum**pow,"determinant lower bound");
        stats.determinantBounds++;
      }
    }
    stats.frames++;
    return {k,tau,d2};
  }
  for(let good=1;good<=4;good++) {
    const dim=2*good;
    for(const [u,v,s] of triples) {
      const K=zeros(dim,dim);
      for(let i=0;i<good;i++) {
        K[i][i]=u*u; K[i+good][i+good]=v*v; K[i][i+good]=K[i+good][i]=u*v;
      }
      for(let J=1;J<=good;J++) {
        // Cancellation consumes exactly alpha omitted leverage per lost mode.
        for(let lost=0;lost<=J;lost++) {
          const N=zeros(dim,J);
          for(let j=0;j<J;j++) {
            N[j][j]=j<lost?v:s; N[j+good][j]=j<lost?-u:0n;
          }
          const z=fixture(N,s,K,s*s,u*u,good,J);
          check(z.k===lost&&z.tau===BigInt(lost)*u*u,"sharp cancellation control"); stats.cancellationControls++;
        }
        for(let f=0;f<12;f++) {
          let N=eye(dim).map(r=>r.slice(0,J)),D=1n;
          for(let j=0;j<f;j++) {
            let a=rand(dim),b=rand(dim-1); if(b>=a)b++;
            const [c,sn,q]=triples[rand(triples.length)];
            const ra=N[a].slice(),rb=N[b].slice(), sign=rand(2)?1n:-1n;
            N=N.map(r=>r.map(x=>x*q));
            N[a]=ra.map((x,k)=>c*x-sign*sn*rb[k]);
            N[b]=rb.map((x,k)=>sign*sn*ra[k]+c*x);
            D*=q;
          }
          fixture(N,D,K,s*s,u*u,good,J);
        }
      }
    }
  }
  // Actual cyclic projection: four roots of unity, p=2, the lift of {1}.
  // Rows 0 and 1 are residue-injective. On Fourier rows 0..3 the
  // restriction matrix is (1/2) when i-j is even and 0 otherwise.
  const K=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>(i-j)%2===0?1n:0n));
  for(const [u,v,s] of triples) {
    for(const sign of [-1n,1n]) {
      const N=[[u,0n],[0n,v],[sign*v,0n],[0n,sign*u]];
      fixture(N,s,K,2n,1n,2,2); stats.cyclicControls++;
    }
  }
  return stats;
}
console.log(JSON.stringify(run()));
