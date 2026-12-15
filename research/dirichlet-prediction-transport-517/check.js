'use strict';
function replay(){
 const abs=x=>x<0n?-x:x;
 function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a}
 function q(a,b=1n){a=BigInt(a);b=BigInt(b);if(b===0n)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let d=gcd(a,b);return [a/d,b/d]}
 const z=q(0),o=q(1),add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>q(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a),sq=a=>mul(a,a),isz=a=>a[0]===0n,pow=(a,n)=>q(a[0]**BigInt(n),a[1]**BigInt(n));
 const sum=a=>a.reduce(add,z);
 function assert(b,s){if(!b)throw Error(s)}
 function conv(a,b){let c=Array(a.length+b.length-1).fill(z);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=add(c[i+j],mul(a[i],b[j]));return c}
 function gram(a,J){let g=Array.from({length:J},(_,d)=>sum(a.slice(d).map((v,i)=>mul(v,a[i]))));return Array.from({length:J},(_,i)=>Array.from({length:J},(_,j)=>g[Math.abs(i-j)]))}
 function detInv(A){
   let n=A.length,B=A.map((row,i)=>row.concat(Array.from({length:n},(_,j)=>i===j?o:z))),d=o;
   for(let i=0;i<n;i++){
     let k=i;while(k<n&&isz(B[k][i]))k++;if(k===n)throw Error("singular Gram");
     if(k!==i){[B[i],B[k]]=[B[k],B[i]];d=neg(d)}
     let p=B[i][i];d=mul(d,p);for(let l=i;l<2*n;l++)B[i][l]=div(B[i][l],p);
     for(let j=0;j<n;j++)if(j!==i){let v=B[j][i];for(let l=i;l<2*n;l++)B[j][l]=sub(B[j][l],mul(v,B[i][l]));}
   }return {d,inv:B.map(row=>row.slice(n))};
 }
 function projection(a,J,inv){
   if(!J)return [];
   const N=a.length+J-1;
   const C=Array.from({length:N},(_,i)=>Array.from({length:J},(_,j)=>a[i-j]||z));
   const R=C.map(row=>Array.from({length:J},(_,j)=>sum(row.map((v,k)=>mul(v,inv[k][j])))));
   return R.map(row=>C.map(c=>sum(row.map((v,k)=>mul(v,c[k])))));
 }
 function polynomial(b,reflect=()=>false){let a=[o];for(let i=0;i<b.length;i++)a=conv(a,reflect(i)?[neg(b[i]),o]:[o,neg(b[i])]);return a}
 function logUpper(x,L=12){const y=sub(o,x);let t=y,s=z;for(let k=1;k<=L;k++){s=add(s,div(t,q(k)));t=mul(t,y)}return add(s,div(t,mul(q(L+1),x)))}
 function logLower(x,L=12){const y=sub(o,x);let t=y,s=z;for(let k=1;k<=L;k++){s=add(s,div(t,q(k)));t=mul(t,y)}return s}
 const count={fixtures:0,gramNormalization:0,projectionTrace:0,projectionIdempotence:0,positiveDiagonal:0,momentPrefixBound:0,strongLogLowerCertificate:0,maskCauchy:0,maskDirichletLower:0,determinantMidpoint:0,inwardEvaluation:0,inwardDerivative:0,inwardEnergy:0};
 for(let seed=0;seed<36;seed++){
   let m=1+seed%4,b=Array.from({length:m},(_,i)=>q((seed%9+i*3)%9-4,7));
   let E=polynomial(b),f=polynomial(b,i=>(i+seed)%2===0);
   for(let J=0;J<=5;J++){
     let G=gram(f,J),other=gram(E,J),{d,inv}=detInv(G);
     assert(G.every((row,i)=>row.every((v,j)=>eq(v,other[i][j]))),"reflected modulus Gram");count.gramNormalization++;
     let P=projection(f,J,inv),N=P.length;
     assert(eq(sum(P.map((row,i)=>row[i])),q(J)),"trace");count.projectionTrace++;
     for(let i=0;i<N;i++){
       assert(le(z,P[i][i])&&le(P[i][i],o),"diagonal");count.positiveDiagonal++;
       for(let j=0;j<N;j++){assert(eq(sum(P[i].map((v,k)=>mul(v,P[k][j]))),P[i][j]),"idempotence");count.projectionIdempotence++;}
     }
     let x=d;for(let u of b)for(let v of b)x=mul(x,sub(o,mul(u,v)));
     assert(le(x,o)&&!isz(x),"determinant envelope ratio");
     let upper=logUpper(x),lower=logLower(x),err=z,cn=[],mom=[];
     for(let n=1;n<=12;n++){
       const c=neg(sum(b.map(t=>pow(t,n))));
       const M=sum(P.slice(0,Math.max(0,N-n)).map((row,i)=>row[i+n]));
       cn.push(c);mom.push(M);
       err=add(err,div(sq(sub(c,M)),q(n)));
       assert(le(err,upper),"Dirichlet moment bound");count.momentPrefixBound++;
       if(le(err,lower))count.strongLogLowerCertificate++;
     }
     for(let den of [2,3]){
       const x0=q(1,den),x2=sq(x0),scale0=div(x0,sub(o,x2));
       for(const w of [x0,neg(x0)]){
         const DH=neg(sum(b.map(v=>div(mul(v,w),sub(o,mul(v,w))))));
         let PM=z;
         for(let n=1;n<N;n++)PM=add(PM,mul(pow(w,n),sum(P.slice(0,N-n).map((row,i)=>row[i+n]))));
         assert(le(sq(sub(DH,PM)),mul(upper,sq(scale0))),"Dirichlet inward evaluation");count.inwardEvaluation++;
         const plus=sub(mul(div(sub(o,x0),x0),DH),q(J));
         const minus=sub(mul(div(add(o,x0),x0),neg(DH)),q(J));
         if(le(z,plus))assert(le(sq(plus),div(upper,sq(add(o,x0)))),"positive derivative budget");
         if(le(z,minus))assert(le(sq(minus),div(upper,sq(sub(o,x0)))),"negative derivative budget");
         count.inwardDerivative+=2;
       }
       const en=E.map((v,i)=>mul(sq(v),pow(x2,i)));
       const mu=div(sum(en.map((v,i)=>mul(v,q(i)))),sum(en));
       const dmu=sub(mul(div(sub(o,x0),x0),mu),q(J));
       if(le(z,dmu))assert(le(sq(dmu),div(upper,sq(add(o,x0)))),"inward energy budget");
       count.inwardEnergy++;
     }
     for(let cutoff=0;cutoff<=N+1;cutoff++){
       const eta=sum(P.map((row,i)=>i>cutoff?row[i]:z));
       const occupied=new Set(Array.from({length:N},(_,i)=>i).filter(i=>i<=cutoff&&Array.from({length:J},(_,j)=>f[i-j]||z).some(v=>!isz(v))));
       let maskedLower=z;
       for(let n=1;n<=12;n++)if(!Array.from(occupied).some(i=>occupied.has(i+n))){
         assert(le(sq(mom[n-1]),mul(q(J),eta)),"masked moment Cauchy");count.maskCauchy++;
         // Since |c-M| >= max(0,|c|-|M|), check exact stronger finite error
         // (actual |M| replaces the potentially looser sqrt(J eta)).
         let C=q(abs(cn[n-1][0]),cn[n-1][1]),M=q(abs(mom[n-1][0]),mom[n-1][1]);
         let diff=sub(C,M);if(le(z,diff))maskedLower=add(maskedLower,div(sq(diff),q(n)));
       }
       assert(le(maskedLower,err),"masked positive pressure");count.maskDirichletLower++;
     }
     let b2=Array.from({length:1+seed%3},(_,i)=>q((seed+2*i)%5-2,5)),E2=polynomial(b2);
     let d0=detInv(gram(conv(E,E2),J)).d,d1=detInv(gram(conv(E,E),J)).d,d2=detInv(gram(conv(E2,E2),J)).d;
     assert(le(sq(d0),mul(d1,d2)),"convex midpoint");count.determinantMidpoint++;
     count.fixtures++;
   }
 }
 return count;
}
console.log(JSON.stringify(replay()));
