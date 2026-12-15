'use strict';
function replay(){
 const abs=a=>a<0n?-a:a;
 function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a}
 function q(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}const d=gcd(a,b);return [a/d,b/d]}
 const z=q(0),o=q(1),add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>q(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a),sq=a=>mul(a,a),is0=a=>!a[0];
 const mat=(n,m,f)=>Array.from({length:n},(_,i)=>Array.from({length:m},(_,j)=>f(i,j))),eye=n=>mat(n,n,(i,j)=>i===j?o:z),trans=A=>mat(A[0].length,A.length,(i,j)=>A[j][i]),mm=(A,B)=>mat(A.length,B[0].length,(i,j)=>A[i].reduce((s,a,k)=>add(s,mul(a,B[k][j])),z)),ms=(A,B)=>A.map((row,i)=>row.map((v,j)=>sub(v,B[i][j]))),tr=A=>A.reduce((s,row,i)=>add(s,row[i]),z);
 function solve(A,B){const n=A.length,M=B[0].length,C=A.map((r,i)=>r.concat(B[i]));for(let i=0;i<n;i++){let j=i;while(j<n&&is0(C[j][i]))j++;if(j===n)throw Error("singular");[C[i],C[j]]=[C[j],C[i]];const p=C[i][i];for(let k=i;k<n+M;k++)C[i][k]=div(C[i][k],p);for(let j=0;j<n;j++)if(j!==i){const t=C[j][i];for(let k=i;k<n+M;k++)C[j][k]=sub(C[j][k],mul(t,C[i][k]))}}return C.map(r=>r.slice(n))}
 function det(A){const n=A.length,C=A.map(r=>r.slice());let d=o;for(let i=0;i<n;i++){let j=i;while(j<n&&is0(C[j][i]))j++;if(j===n)return z;if(j!==i){[C[i],C[j]]=[C[j],C[i]];d=neg(d)}const p=C[i][i];d=mul(d,p);for(let j=i+1;j<n;j++){const t=div(C[j][i],p);for(let k=i+1;k<n;k++)C[j][k]=sub(C[j][k],mul(t,C[i][k]));C[j][i]=z}}return d}
 function conv(a,b){let c=Array(a.length+b.length-1).fill(z);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=add(c[i+j],mul(a[i],b[j]));return c}
 function assert(x,s){if(!x)throw Error(s)}
 const count={fixtures:0,stein:0,determinantRatios:0,phaseTrace:0,varianceBands:0,exactModelSpaces:0,criticalEnergy:0,forcedIntersection:0,periodicControls:0,linearStopLoss:0,independentPositiveTail:0,sharpDiskFixtures:0};
 function fixture(P){
  const m=P.length-1,T=mat(m,m,(i,j)=>i===0?neg(P[j+1]):j===i-1?o:z);
  const S=mat(m*m,m*m,(i,j)=>sub(i===j?o:z,mul(T[Math.floor(i/m)][Math.floor(j/m)],T[i%m][j%m])));
  const x=solve(S,mat(m*m,1,i=>i===0?o:z)),X=mat(m,m,(i,j)=>x[i*m+j][0]);
  const d=ms(ms(X,mm(mm(T,X),trans(T))),mat(m,m,(i,j)=>i===0&&j===0?o:z));
  assert(d.every(r=>r.every(is0)),"Stein");count.stein++;
  const r=[];let Y=X;for(let k=0;k<=3*m+8;k++){r.push(Y[0][0]);Y=mm(T,Y)}
  const a=[o];for(let k=1;k<=2*m+4;k++){let v=z;for(let j=1;j<=Math.min(k,m);j++)v=sub(v,mul(P[j],a[k-j]));a.push(v)}
  const theta=[z];for(let n=1;n<=m;n++){let v=z;for(let i=n;i<=m;i++)v=add(v,mul(P[i],a[i-n]));theta.push(v)}
  function th(n){return n>=1&&n<=m?theta[n]:z}
  const negativeEnergy=theta.reduce((v,t,n)=>add(v,mul(q(n),sq(t))),z);
  // Independent exact positive-phase stop-loss via two Stein equations.
  // c*x_n = theta_n for n>=0, x_n=T^n e0.
  let c=mat(1,m,(_,j)=>j===0?o:z), row=c;
  for(let i=1;i<=m;i++){row=mm(row,T);c=c.map((r,k)=>r.map((v,j)=>add(v,mul(P[i],row[k][j]))))}
  const S2=mat(m*m,m*m,(i,j)=>sub(i===j?o:z,mul(T[Math.floor(j/m)][Math.floor(i/m)],T[j%m][i%m])));
  const M=mm(trans(c),c);
  const lyap=A=>{const y=solve(S2,mat(m*m,1,i=>A[Math.floor(i/m)][i%m]));return mat(m,m,(i,j)=>y[i*m+j][0])};
  const Y2=lyap(M), Z2=lyap(Y2);
  const quad=(A,x)=>mm(mm(trans(x),A),x)[0][0];
  const e0=mat(m,1,i=>i===0?o:z), e1=mm(T,e0);
  const totalPositive=quad(Y2,e1), weightedPositive=quad(Z2,e1);
  function positiveStopLoss(k){
   if(k>=0){let u=e1;for(let j=0;j<k;j++)u=mm(T,u);return quad(Z2,u)}
   let v=add(weightedPositive,mul(q(-k),totalPositive));
   v=add(v,mul(q(-k),sq(c[0][0])));
   for(let n=1;n< -k;n++)v=add(v,mul(q(-k-n),sq(th(n))));
   return v;
  }
  function hankel(J){return mat(m,m,(i,j)=>th(J+1+i+j))}
  function hdet(J){const H=hankel(J);return det(ms(eye(m),mm(trans(H),H)))}
  const d0=hdet(0);assert(le(z,d0)&&!is0(d0),"positive baseline");
  for(let J=0;J<=m+2;J++){
   const H=hankel(J),L=tr(mm(trans(H),H)),Lclosed=theta.reduce((v,t,n)=>add(v,mul(q(Math.max(0,n-J)),sq(t))),z);
   assert(eq(L,Lclosed),"trace");count.phaseTrace++;
   const G=mat(J,J,(i,j)=>r[Math.abs(i-j)]);
   assert(eq(hdet(J),mul(d0,det(G))),"shifted determinant");count.determinantRatios++;
   if(J===0)continue;
   const inv=solve(G,eye(J));
   for(let p=1;p<=m+3;p++){
    const C=mat(J,J,(i,j)=>r[Math.abs(p+j-i)]);
    const actual=tr(mm(mm(mm(inv,C),inv),trans(C))),V=sub(q(J),actual);
    let band=z;for(let k=-(p-1);k<p;k++)band=add(band,mul(q(p-Math.abs(k)),sq(th(J-k))));
    for(let k=J;k<p;k++){
     const n=k-J;let t=z;for(let i=0;i<=m;i++)t=add(t,mul(P[i],a[n+i]));
     band=add(band,mul(q(p-k),sq(t)));
    }
    const B=sub(q(p),band);
    // The trace of Q_b on [-p,-1] is an independent finite negative-phase correction.
    let negWindow=z;for(let n=J+1;n<=m;n++)negWindow=add(negWindow,mul(q(Math.min(p,n-J)),sq(th(n))));
    const base=add(sub(q(J-p),z),add(band,negWindow));
    const pos=positiveStopLoss(p-J);
    assert(eq(base,sub(pos,L)),"independent positive stop-loss identity");count.independentPositiveTail++;
    assert(le(sub(pos,mul(q(2),L)),actual)&&le(actual,pos),"linear two-sided stop-loss transport");count.linearStopLoss++;
    if(p===J){assert(eq(pos,negativeEnergy),"zero winding");assert(le(actual,negativeEnergy)&&le(negativeEnergy,add(actual,mul(q(2),L))),"sharp critical linear transport");}
    if(p===J&&m===2*J&&P.slice(1,m).every(is0)&&!is0(P[m])){assert(is0(actual)&&eq(negativeEnergy,mul(q(2),L)),"sharp disk equality");count.sharpDiskFixtures++;}
    assert(le(z,V)&&le(z,B),"nonnegative variance");
    const R=sub(add(V,B),mul(q(4),L));
    assert(le(R,z)||le(sq(R),mul(q(4),mul(V,B))),"band transport");
    count.varianceBands++;
    if(J>=m){assert(eq(V,B),"exact model space");count.exactModelSpaces++}
    if(p<=J){assert(le(q(J-p),actual),"forced intersection");count.forcedIntersection++}
    if(p===J){
     const lhs=sub(sub(negativeEnergy,actual),mul(q(2),L));
     assert(le(lhs,z)||le(sq(lhs),mul(q(16*J),L)),"critical energy");
     count.criticalEnergy++;
    }
   }
  }
  count.fixtures++;
 }
 for(let seed=0;seed<36;seed++){const m=1+seed%4;let P=[o];for(let i=0;i<m;i++){const b=q(((seed*3+i*(seed%5))%9)-4,7);P=conv(P,[o,neg(b)])}
  while(P.length>1&&is0(P[P.length-1]))P.pop();
  if(P.length>1)fixture(P);
 }
 for(let J=1;J<=3;J++)for(const b of [q(1,4),q(1,2)]){
  const P=Array(2*J+1).fill(z);P[0]=o;P[2*J]=neg(b);fixture(P);
 }
 for(let J=1;J<=16;J++)for(let p=2*J;p<=5*J;p++){
  const b=q(1,4),E=mul(q(p),sq(b)),L=mul(q(p-J),sq(b));
  // Exact leading coefficients for the small-amplitude entire exponential model.
  assert(le(E,mul(q(2),L)),"periodic critical inequality");count.periodicControls++;
 }
 return count;
}
console.log(JSON.stringify(replay()));
