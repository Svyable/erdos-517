"use strict";
// Exact rational regression for the reflected frozen-lane proof.
const check = function check(){
 const assert=(b,m)=>{if(!b)throw Error(m)};
 const abs=x=>x<0n?-x:x, gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a||1n};
 const R=(a,b=1)=>{a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]};
 const add=(a,b)=>R(a[0]*b[1]+b[0]*a[1],a[1]*b[1]), neg=a=>[-a[0],a[1]], sub=(a,b)=>add(a,neg(b)), mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]), div=(a,b)=>R(a[0]*b[1],a[1]*b[0]), pow=(a,n)=>n<0?pow(R(a[1],a[0]),-n):R(a[0]**BigInt(n),a[1]**BigInt(n)), le=(a,b)=>a[0]*b[1]<=b[0]*a[1], eq=(a,b)=>le(a,b)&&le(b,a), ab=a=>R(abs(a[0]),a[1]);
 const zero=R(0),one=R(1); let counts={filters:0,band:0,reflection:0,cubic:0,lockedJets:0,productJets:0,sharpJets:0};
 function logInterval(rho){const x=div(sub(one,rho),add(one,rho)), x2=pow(x,2);let lo=zero;for(let j=0;j<20;j++)lo=add(lo,div(mul(R(2),pow(x,2*j+1)),R(2*j+1)));return [lo,add(lo,div(mul(R(2),pow(x,41)),mul(R(41),sub(one,x2))))]}
 for(let P=1;P<=12;P++)for(let k=1;k<=Math.floor((P+2)/2);k++){
   const b=P+k-1,m=b+k-1, coeff=Array(m+1).fill(0);for(let j=0;j<k;j++){coeff[j]=1;coeff[b+j]=-1}
   const W=Array.from({length:m+1},(_,n)=>R(coeff.slice(n).reduce((s,x,j)=>s+x*coeff[j],0),2*k));
   assert(eq(W[0],one),"normalization");counts.filters++;
   let absSum=zero, curvature=zero;for(let n=1;n<=m;n++){absSum=add(absSum,ab(W[n]));curvature=add(curvature,mul(R(-2*n*n),W[n]))}
   assert(le(absSum,R(k)),"l1 bound");assert(eq(curvature,R(k*b*b)),"cubic sharp curvature");counts.cubic+=2;
   for(let sample=0;sample<7;sample++){let g=Array.from({length:m+1},(_,n)=>R(n?((n*17+sample*11)%19)-9:0));let exact=zero,formula=zero;for(let n=1;n<=m;n++)exact=sub(exact,mul(W[n],g[n]));
     for(let i=0;i<k;i++)for(let j=0;j<k;j++)formula=add(formula,div(g[b+j-i],R(2*k)));
     for(let l=1;l<k;l++)formula=sub(formula,mul(R(k-l,k),g[l]));assert(eq(exact,formula),"block pressure");counts.band++;}
   const g=Array.from({length:m+1},(_,n)=>R(n>=P?7:0));let pressure=zero;for(let n=1;n<=m;n++)pressure=sub(pressure,mul(W[n],g[n]));assert(eq(pressure,R(7*k,2)),"equal band");counts.band++;
   for(const [re,im] of [[R(1),R(0)],[R(0),R(1)],[R(-1),R(0)],[R(3,5),R(4,5)],[R(-5,13),R(12,13)]]){
      let c=[one],x=one,y=zero;for(let n=1;n<=m;n++){[x,y]=[sub(mul(x,re),mul(y,im)),add(mul(x,im),mul(y,re))];c.push(x)}
      let wt=one;for(let n=1;n<=m;n++)wt=add(wt,mul(R(2),mul(W[n],c[n])));assert(le(zero,wt),"positive weight");counts.filters++;
      let qre=zero,qim=zero;x=one;y=zero;for(let n=0;n<=m;n++){qre=add(qre,mul(R(coeff[n]),x));qim=add(qim,mul(R(coeff[n]),y));[x,y]=[sub(mul(x,re),mul(y,im)),add(mul(x,im),mul(y,re))]}
      assert(eq(wt,div(add(pow(qre,2),pow(qim,2)),R(2*k))),"independent norm square");counts.filters++;
      for(const rho of [R(1,2),R(2,3),R(9,10),R(99,100),R(999,1000)]){
        const [tl,tu]=logInterval(rho);let refl=zero;for(let n=1;n<=m;n++)refl=add(refl,div(mul(mul(W[n],c[n]),sub(pow(rho,-n),pow(rho,n))),R(n)));
        const a=sub(refl,mul(tl,sub(wt,one))),bb=sub(refl,mul(tu,sub(wt,one)));const upper=mul(mul(R(k*m*m,3),pow(tl,3)),pow(rho,-m));
        assert(le(ab(a),upper)&&le(ab(bb),upper),"reflected cubic error");counts.reflection++;
        if(eq(re,one)){assert(le(add(tu,refl),zero),"negative kernel at zero of filter");counts.cubic++}
      }
   }
 }
 function expJet(g,N){let a=Array(N+1).fill(zero);a[0]=one;for(let n=1;n<=N;n++){let s=zero;for(let j=1;j<=n;j++)s=add(s,mul(mul(R(j),g[j]),a[n-j]));a[n]=div(s,R(n))}return a}
 function conv(a,b,n){let s=zero;for(let j=0;j<=n;j++)s=add(s,mul(a[j],b[n-j]));return s}
 for(let d=2;d<=5;d++)for(let P=1;P<=4;P++)for(let A=1;A<=3;A++){
   const N=3*d*P+2, a=Array(N+1).fill(zero),g=Array(N+1).fill(zero);a[0]=one;
   for(let n=1;n<=N;n++){let s=zero;for(let j=1;j<n;j++)s=add(s,mul(mul(R(j),g[j]),a[n-j]));s=div(s,R(n));if(n%d===0&&n/d>=P&&n/d<=2*P){g[n]=R(A);a[n]=add(s,g[n])}else{a[n]=R(n===1?1:0);g[n]=sub(a[n],s)}}
   const replay=expJet(g,N), h=g.map((x,n)=>n%d?x:zero),minus=g.map((x,n)=>n%d?zero:neg(x)),eh=expJet(h,N),em=expJet(minus,N);
   for(let n=0;n<=N;n++){assert(eq(a[n],replay[n]),"locked exponential");if(n%d===1)assert(eq(replay[n],R(n===1?1:0)),"frozen lane");if(n%d===0&&n/d>=P&&n/d<=2*P)assert(eq(g[n],R(A)),"active band");counts.lockedJets++;assert(eq(eh[n],conv(em,a,n)),"lattice division");if(n%d===1)assert(eq(eh[n],em[n-1]),"frozen projection");counts.productJets++}
 }
 for(let K=2;K<=12;K++)for(const rho of [R(1,2),R(3,4),R(9,10)]){
   const g=Array.from({length:K+2},(_,n)=>n&&n<K?div(pow(rho,-n),R(n)):zero),e=expJet(g,K+1);
   for(let n=1;n<K;n++){assert(eq(sub(e[n],div(e[n-1],rho)),zero),"sharp lane blank jet");counts.sharpJets++}
 }
 return counts;
};
console.log(JSON.stringify(check()));
