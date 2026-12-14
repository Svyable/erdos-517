'use strict';
function replay(){
 const abs=x=>x<0n?-x:x;
 function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a}
 function q(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g]}
 const z=q(0),o=q(1),add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>q(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),sq=a=>mul(a,a),le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a),is0=a=>!a[0],ab=a=>q(abs(a[0]),a[1]),pos=a=>le(a,z)?z:a,pow=(a,n)=>q(a[0]**BigInt(n),a[1]**BigInt(n));
 const sum=a=>a.reduce(add,z);
 function assert(b,msg){if(!b)throw Error(msg)}
 function conv(a,b){let c=Array(a.length+b.length-1).fill(z);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=add(c[i+j],mul(a[i],b[j]));return c}
 function evalp(a,x){return a.reduceRight((s,c)=>add(mul(s,x),c),z)}
 function slope(a,x){return div(evalp(a.map((c,n)=>mul(q(n),c)),x),evalp(a,x))}
 function logmom(a,N){
   const b=a.map(v=>div(v,a[0])),c=[z];
   for(let n=1;n<=N;n++){let s=mul(q(n),b[n]||z);for(let k=1;k<n;k++)s=sub(s,mul(c[k],b[n-k]||z));c.push(s)}
   return c
 }
 function gram(a,L){
   const cor=Array.from({length:L},(_,d)=>sum(a.slice(d).map((v,k)=>mul(v,a[k]))));
   return Array.from({length:L},(_,i)=>Array.from({length:L},(_,j)=>cor[Math.abs(i-j)]))
 }
 function det(A){
   let B=A.map(row=>row.slice()),d=o;
   for(let i=0;i<B.length;i++){let k=i;while(k<B.length&&is0(B[k][i]))k++;if(k===B.length)return z;
     if(k!==i){[B[i],B[k]]=[B[k],B[i]];d=neg(d)}
     let p=B[i][i];d=mul(d,p);for(let k=i+1;k<B.length;k++){let f=div(B[k][i],p);for(let j=i+1;j<B.length;j++)B[k][j]=sub(B[k][j],mul(f,B[i][j]));B[k][i]=z;}
   }return d;
 }
 function solve(A,b){
   let n=A.length,B=A.map((row,i)=>row.concat([b[i]]));
   for(let i=0;i<n;i++){let k=i;while(k<n&&is0(B[k][i]))k++;assert(k<n,"singular");[B[i],B[k]]=[B[k],B[i]];
     let p=B[i][i];for(let j=i;j<=n;j++)B[i][j]=div(B[i][j],p);
     for(let k=0;k<n;k++)if(k!==i){let f=B[k][i];for(let j=i;j<=n;j++)B[k][j]=sub(B[k][j],mul(f,B[i][j]));}
   }return B.map(row=>row[n])
 }
 function predict(a,j){
   let G=gram(a,j+1);
   let p=[o,...solve(G.slice(1).map(row=>row.slice(1)),G.slice(1).map(row=>neg(row[0])))];
   let residual=conv(a,p),e=sum(residual.map(sq));
   assert(eq(e,div(det(G),det(gram(a,j)))),"prediction determinant ratio");
   return {p,residual,e};
 }
 function witness(v,c){
   const norm=sum(v.map(sq));let k=z,b=z;
   for(let n=1;n<v.length;n++){const gamma=sum(v.slice(n).map((u,i)=>mul(u,v[i])));k=sub(k,mul(q(2),mul(c[n],gamma)));b=add(b,mul(q(8*n),ab(gamma)))}
   return [div(k,norm),div(b,norm)];
 }
 function lower(k,b,j){
   let d=pos(sub(k,q(j)));if(is0(b)){assert(is0(d),"degenerate witness");return z}return sq(div(d,b));
 }
 function checkLower(k,b,j,e){assert(le(lower(k,b,j),sub(e,o)),"root-moment prediction bound")}
 function mean(a,x){const w=a.map((v,n)=>mul(sq(v),pow(x,2*n)));return div(sum(w.map((v,n)=>mul(q(n),v))),sum(w))}
 const counts={fixtures:0,predictions:0,logRecursions:0,psdPrincipalMinors:0,momentErrors:0,witnessBounds:0,positiveWitnessBounds:0,determinantProducts:0,pointSlopeBounds:0,actualEnergyBounds:0,reflectedRootCoefficients:0,strictMultiWitness:0};
 function fixture(E,betas,roots,period){
   let O=E.slice(),F=E.slice();
   for(const b of roots){O=conv(O,[o,neg(b)]);F=conv(F,[neg(b),o])}
   const N=Math.max(12,3*period+1),c=logmom(O,N),cE=logmom(E,N),cF=logmom(F,N);
   // E is the product of factors (1-beta w^period), so this checks
   // power sums without numerical root extraction, including reflected roots.
   for(let n=1;n<=N;n++){
     let exact=n%period?z:neg(mul(q(period),sum(betas.map(b=>pow(b,n/period)))));
     assert(eq(cE[n],exact),"log recursion");counts.logRecursions++;
     assert(eq(c[n],sub(exact,sum(roots.map(b=>pow(b,n))))),"outer correction");
     assert(eq(c[n],sub(add(cF[n],sum(roots.map(b=>div(o,pow(b,n))))),sum(roots.map(b=>pow(b,n))))),"actual root power sums");
     counts.reflectedRootCoefficients++;
   }
   let vs=[];
   for(let t=0;t<5;t++)vs.push(Array.from({length:5+t},(_,i)=>q(((i*i+3*t*i+t+2)%5)-2)));
   for(let d=2;d<=4;d++){
     let v=Array((d-1)*period+1).fill(z);
     for(let i=0;i<d;i++)v[i*period]=q(i%2?-1:1);
     vs.push(v);
   }
   const tests=vs.map(v=>witness(v,c));
   if(!roots.length && betas.every(b=>le(b,z))){
      const a=tests[tests.length-1][0];
      // Other higher power sums of this finite polynomial can also contribute;
      // this is only a strict numerical comparison on a finite fixture.
      if(!le(a,ab(c[period])))counts.strictMultiWitness++;
   }
   const preds=[];
   for(let j=0;j<=6;j++){
     const {p,e}=predict(O,j),u=logmom(p,N).map(neg),res=logmom(conv(O,p),N);
     assert(le(o,e),"constant coefficient energy");
     for(let n=1;n<=N;n++){
       assert(eq(res[n],sub(c[n],u[n])),"residual log identity");
       assert(le(sq(sub(c[n],u[n])),mul(q(16*n*n),sub(e,o))),"coefficient bound");counts.momentErrors++;
     }
     // The finite predictor's Toeplitz matrix of disk-root power sums.
     const T=Array.from({length:5},(_,i)=>Array.from({length:5},(_,l)=>i===l?q(j):u[Math.abs(i-l)]));
     for(let mask=1;mask<32;mask++){
       let inds=Array.from({length:5},(_,i)=>i).filter(i=>mask&(1<<i));
       assert(le(z,det(inds.map(i=>inds.map(l=>T[i][l])))),"positive disk moment matrix");
       counts.psdPrincipalMinors++;
     }
     for(const [k,b] of tests){checkLower(k,b,j,e);counts.witnessBounds++;if(!is0(lower(k,b,j)))counts.positiveWitnessBounds++}
     for(const x of [q(1,2),q(3,4)]){
       const bm=div(q(4),sub(o,x)),bp=div(mul(q(4),add(o,x)),sq(sub(o,x)));
       for(const angle of [x,neg(x)]){
         let s=slope(O,angle);
         checkLower(mul(div(sub(o,x),x),s),bm,j,e);counts.pointSlopeBounds++;
         checkLower(mul(div(add(o,x),x),neg(s)),bp,j,e);counts.pointSlopeBounds++;
       }
       const rho=roots.reduce((r,b)=>le(r,ab(b))?ab(b):r,z),m=q(roots.length);
       const err=add(m,add(div(mul(m,rho),sub(x,rho)),div(mul(m,mul(rho,x)),sub(o,mul(rho,x)))));
       const k=mul(div(sub(o,x),x),sub(mean(F,x),err));
       checkLower(k,bm,j,e);counts.actualEnergyBounds++;
     }
     preds.push(e);counts.predictions++;
   }
   for(let J=0;J<5;J++){
     const L=7,ratio=div(det(gram(O,L)),det(gram(O,J)));
     const prod=preds.slice(J,L).reduce(mul,o);assert(eq(ratio,prod),"telescoping determinant");
     for(const [k,b] of tests){
       let lb=o;for(let j=J;j<L;j++)lb=mul(lb,add(o,lower(k,b,j)));
       assert(le(lb,ratio),"finite cumulative prediction inequality");counts.determinantProducts++;
     }
   }
   counts.fixtures++;
 }
 for(let seed=0;seed<24;seed++){
   let period=1+seed%3,betas=Array.from({length:2+seed%5},(_,i)=>q(-1-((i+seed)%4),8));
   if(seed%4===0)betas[0]=q(1,5);
   let E=[o];for(const b of betas){let f=Array(period+1).fill(z);f[0]=o;f[period]=neg(b);E=conv(E,f)}
   const roots=seed%3===0?[q(1,8),q(-1,9)]:seed%3===1?[q(1,10)]:[];
   fixture(E,betas,roots,period);
 }
 assert(counts.positiveWitnessBounds>0,"nonvacuous penalties");
 return counts;
}
console.log(JSON.stringify(replay()));
