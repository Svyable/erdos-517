'use strict';
function replay(){
 const assert=(x,s)=>{if(!x)throw Error(s)};
 const sum=a=>a.reduce((x,y)=>x+y,0n),abs=x=>x<0n?-x:x;
 function det(A){const n=A.length;if(n===0)return 1n;let b=A.map(r=>r.slice()),sign=1n,prev=1n;
 for(let i=0;i<n-1;i++){let j=i;while(j<n&&b[j][i]===0n)j++;if(j===n)return 0n;if(j!==i){[b[j],b[i]]=[b[i],b[j]];sign=-sign}let v=b[i][i];for(let k=i+1;k<n;k++)for(let l=i+1;l<n;l++){let u=b[k][l]*v-b[k][i]*b[i][l];assert(u%prev===0n,"exact Bareiss");b[k][l]=u/prev}for(let k=i+1;k<n;k++)b[k][i]=0n;prev=v}
 return sign*b[n-1][n-1]}
 const gram=(C,J)=>Array.from({length:J},(_,i)=>Array.from({length:J},(_,j)=>sum(C.map(r=>r[i]*r[j]))));
 const adj=A=>A.map((r,i)=>r.map((_,j)=>((i+j)%2?-1n:1n)*det(A.filter((_,k)=>k!==j).map(row=>row.filter((_,k)=>k!==i)))));
 const mul=(A,B)=>A.map(r=>B[0].map((_,j)=>sum(r.map((v,k)=>v*B[k][j]))));
 const trace=A=>sum(A.map((r,i)=>r[i]));
 const quadratic=(x,A)=>sum(x.map((v,i)=>v*sum(x.map((u,j)=>u*A[i][j]))));
 const fact=n=>{let a=1n;for(let i=2;i<=n;i++)a*=BigInt(i);return a};
 function tuples(indices,J){const out=[];function walk(v){if(v.length===J){out.push(v);return}for(const i of indices)if(!v.includes(i))walk(v.concat(i))}walk([]);return out}
 function groups(C,indices,J,p){const G=new Map();for(const i of tuples(indices,J)){const v=det(i.map(n=>C[n]));if(v===0n)continue;const key=i.map(n=>n%p).join(",");if(!G.has(key))G.set(key,[]);G.get(key).push({i,v})}return G}
 function weight(d,p){return d===0?3n:Math.abs(d)===p?1n:0n}
 const count={fixtures:0,moduli:0,cyclicTerms:0,goodConstant:0,goodGram:0,retainedMass:0,incidence:0,productMoments:0,quadraticBounds:0,frobeniusBounds:0,periodicControls:0};
 for(let seed=1;seed<=40;seed++){
  const J=1+seed%3,N=6+seed%5,L=N+3;
  const a=Array(L+1).fill(0n);a[0]=1n;
  for(let n=1;n<=L;n++)if((n*3+seed)%5===0 || (n+seed)%7===0)a[n]=BigInt((n+2*seed)%7-3);
  const C=Array.from({length:L+J},(_,i)=>Array.from({length:J},(_,j)=>i>=j&&i-j<=L?a[i-j]:0n));
  const U=C.map((r,i)=>r.some(v=>v!==0n)?i:-1).filter(i=>i>=0&&i<=N);
  const all=C.map((r,i)=>r.some(v=>v!==0n)?i:-1).filter(i=>i>=0);
  const G=gram(C,J),D=det(G),A=adj(G);assert(D>0n,"full rank");
  const lev=C.map(r=>quadratic(r,A));assert(sum(lev)===BigInt(J)*D,"trace");
  const eta=sum(lev.slice(N+1));
  const d=Math.ceil((N+1)/2);
  let tauSum=0n;
  const collisionCount=U.map(()=>0);
  for(let p=d;p<2*d;p++){
   const good=U.filter(i=>!U.some(j=>i!==j&&(i-j)%p===0));
   const bad=U.filter(i=>!good.includes(i));for(let i=0;i<U.length;i++)if(bad.includes(U[i]))collisionCount[i]++;
   const tau=eta+sum(bad.map(i=>lev[i]));tauSum+=tau;
   const GG=gram(good.map(i=>C[i]),J),DG=det(GG);
   assert(DG>=0n&&DG<=D&&DG>=D-tau,"retained Gram product");count.retainedMass++;
   let mass=0n;
   const gr=groups(C,good,J,p);
   for(const arr of gr.values()){assert(arr.length===1,"residue-injective ordered tuple");mass+=arr[0].v**2n;count.cyclicTerms++}
   assert(mass===fact(J)*DG,"constant density mass");count.goodConstant++;
   const W=C.map((r,i)=>C.map((_,j)=>weight(i-j,p)));
   const B=mul(C[0].map((_,j)=>C.map(r=>r[j])),mul(W,C));
   const V=good.map(i=>C[i]);
   const CW=good.map(i=>good.map(j=>weight(i-j,p)));
   const GB=good.length?mul(V[0].map((_,j)=>V.map(r=>r[j])),mul(CW,V)):GG;
   assert(GB.every((r,i)=>r.every((v,j)=>v===3n*GG[i][j])),"scalar good Gram");count.goodGram++;
   let integ=0n;
   for(const arr of groups(C,all,J,p).values())for(const r of arr)for(const s of arr){
    let w=1n;for(let j=0;j<J;j++)w*=weight(r.i[j]-s.i[j],p);integ+=r.v*s.v*w
   }
   assert(integ===fact(J)*det(B),"product moment integral");count.productMoments++;
   const delta=B.map((r,i)=>r.map((v,j)=>v-3n*G[i][j]));
   const badG=G.map((r,i)=>r.map((v,j)=>v-GG[i][j]));
   for(let k=0;k<12;k++){
    const x=Array.from({length:J},(_,i)=>BigInt((seed+k*(i+2)+i*i)%7-3));
    const full=quadratic(x,G),a=quadratic(x,badG),v=abs(quadratic(x,delta)),res=v-2n*a;
    assert(a>=0n&&a<=full,"bad quadratic norm");
    assert(res<=0n||res*res<=16n*a*(full-a),"cross-cut tilt bound");count.quadraticBounds++;
   }
   const AD=mul(A,delta),lhs=trace(mul(AD,AD));
   assert(lhs>=0n&&lhs<=4n*(8n*tau*(BigInt(J)*D-tau)+2n*tau*tau),"coarse squared trace norm");count.frobeniusBounds++;
   count.moduli++;
  }
  const bnd=Math.max(0,U.length-1)*Math.floor(N/d);
  for(let i=0;i<U.length;i++){assert(collisionCount[i]<=bnd,"per-row incidence");count.incidence++}
  assert(tauSum<=BigInt(d)*eta+BigInt(J*bnd)*D,"average weighted incidence");count.incidence++;
  count.fixtures++;
 }
 // exact two-term collision wall and exact noncolliding shifted monomial control.
 for(let p=2;p<=20;p++){
  for(let J=1;J<Math.min(4,p);J++){
   let C=Array.from({length:p+J},(_,i)=>Array.from({length:J},(_,j)=>i===j?2n:i===p+j?1n:0n));
   let G=gram(C,J),W=C.map((r,i)=>C.map((_,j)=>weight(i-j,p))),B=mul(C[0].map((_,j)=>C.map(r=>r[j])),mul(W,C));
   assert(det(G)===5n**BigInt(J)&&det(B)===19n**BigInt(J),"two-term periodic tilt");count.periodicControls++;
   let V=C.slice(0,J);assert(det(gram(V,J))===4n**BigInt(J),"retained mass");count.periodicControls++;
  }
 }
 return count;
}
console.log(JSON.stringify(replay()));
