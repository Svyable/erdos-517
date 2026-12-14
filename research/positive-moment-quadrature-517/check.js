'use strict';
function replay(){
 const assert=(v,m)=>{if(!v)throw Error(m)};
 const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],scale=(a,s)=>[a[0]*s,a[1]*s],norm2=a=>a[0]*a[0]+a[1]*a[1];
 const pow=(a,n)=>{let v=[1n,0n];for(let k=0;k<n;k++)v=mul(v,a);return v};
 const pts=[[65n,0n],[39n,52n],[25n,60n],[0n,65n],[-25n,60n],[-39n,52n],[-65n,0n],[-39n,-52n],[-25n,-60n],[0n,-65n],[25n,-60n],[39n,-52n],[0n,0n],[13n,26n]];
 const counts={barycenterFixtures:0,firstMoments:0,secondOrderMoments:0,blockGram:0,predictionRatios:0,factorialTail:0};
 const W=8n,D=65n*W;
 for(let seed=0;seed<180;seed++){
   const points=Array.from({length:Number(W)},(_,i)=>pts[(seed*13+i*i*7+i*seed)%pts.length]);
   const bary=points.reduce(add,[0n,0n]);
   assert(norm2(bary)<=D*D,"barycenter disk");
   const zs=points.map(z=>scale(z,W));
   const variance=zs.reduce((s,z)=>s+norm2(sub(z,bary)),0n);
   const err1=sub(zs.reduce(add,[0n,0n]),scale(bary,W));
   assert(norm2(err1)===0n,"exact first moment");counts.firstMoments++;
   for(let n=2;n<=12;n++){
     const err=sub(zs.map(z=>pow(z,n)).reduce(add,[0n,0n]),scale(pow(bary,n),W));
     const rhs=BigInt(n*(n-1))*variance*D**BigInt(n-2);
     assert(4n*norm2(err)<=rhs*rhs,"second-order moment bound");
     counts.secondOrderMoments++;
   }
   counts.barycenterFixtures++;
 }
 function gram(a,n){let corr=Array.from({length:n},(_,d)=>a.reduce((s,v,i)=>s+v*(a[i+d]||0n),0n));return Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>corr[Math.abs(i-j)]));}
 function det(A){const n=A.length;if(!n)return 1n;const B=A.map(r=>r.slice());let d=1n,sign=1n;for(let i=0;i<n-1;i++){let j=i;while(j<n&&B[j][i]===0n)j++;if(j===n)return 0n;if(j!==i){[B[i],B[j]]=[B[j],B[i]];sign=-sign}const piv=B[i][i];for(let k=i+1;k<n;k++)for(let l=i+1;l<n;l++){const num=piv*B[k][l]-B[k][i]*B[i][l];assert(num%d===0n,"Bareiss");B[k][l]=num/d}for(let k=i+1;k<n;k++)B[k][i]=0n;d=piv}return sign*B[n-1][n-1]}
 for(let p=2;p<=7;p++)for(let seed=0;seed<5;seed++){
   const a=[16n,BigInt(seed+1),BigInt(2-seed),1n],ap=Array(p*(a.length-1)+1).fill(0n);a.forEach((v,i)=>ap[i*p]=v);
   const d0=Array.from({length:14},(_,j)=>det(gram(a,j)));
   const d=Array.from({length:24},(_,j)=>det(gram(ap,j)));
   for(let j=0;j<24;j++){
     const q=Math.floor(j/p),s=j%p;
     assert(d[j]===d0[q]**BigInt(p-s)*d0[q+1]**BigInt(s),"residue Gram determinant");
     counts.blockGram++;
     if(j<23){assert(d[j+1]*d0[q]===d[j]*d0[q+1],"prediction minimum ratio");counts.predictionRatios++}
   }
 }
 for(let A=1;A<=6;A++)for(let q=2*A;q<=2*A+10;q++){
   let N=q+16,fac=[1n];for(let i=1;i<=N;i++)fac.push(fac[i-1]*BigInt(i));
   const B=n=>BigInt(A)**BigInt(2*n)*(fac[N]/fac[n])**2n;
   let sum=0n;for(let n=q+1;n<=N;n++)sum+=BigInt(n-q)*B(n);
   assert(9n*sum<=16n*B(q+1),"weighted factorial tail");
   counts.factorialTail++;
 }
 return counts;
}
console.log(JSON.stringify(replay()));
