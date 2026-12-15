'use strict';
function replay(){
const abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a}
function q(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]}
const z=q(0),o=q(1),add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>q(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a),sq=a=>mul(a,a),isz=a=>a[0]===0n;
const sum=a=>a.reduce(add,z);
const eye=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?o:z));
const tr=A=>Array.from({length:A[0].length},(_,j)=>A.map(r=>r[j]));
const mm=(A,B)=>A.map(row=>Array.from({length:B[0].length},(_,j)=>sum(row.map((v,k)=>mul(v,B[k][j])))));
const trace=A=>sum(A.map((r,i)=>r[i]));
const scaleRows=(A,w)=>A.map((r,i)=>r.map(v=>mul(v,w[i])));
function det(A){let B=A.map(r=>r.slice()),d=o,n=A.length;for(let i=0;i<n;i++){let j=i;while(j<n&&isz(B[j][i]))j++;if(j===n)return z;if(j!==i){[B[i],B[j]]=[B[j],B[i]];d=neg(d)}let p=B[i][i];d=mul(d,p);for(let j=i+1;j<n;j++){let f=div(B[j][i],p);for(let k=i+1;k<n;k++)B[j][k]=sub(B[j][k],mul(f,B[i][k]));B[j][i]=z}}return d}
function inv(A){let n=A.length,B=A.map((r,i)=>r.concat(eye(n)[i]));for(let i=0;i<n;i++){let j=i;while(j<n&&isz(B[j][i]))j++;if(j===n)throw Error("singular");[B[i],B[j]]=[B[j],B[i]];let p=B[i][i];B[i]=B[i].map(v=>div(v,p));for(let j=0;j<n;j++)if(j!==i){let f=B[j][i];B[j]=B[j].map((v,k)=>sub(v,mul(f,B[i][k])))}}return B.map(r=>r.slice(n))}
const assert=(v,msg)=>{if(!v)throw Error(msg)};
const count={fourierFixtures:0,maskEntries:0,varianceBounds:0,relativeBounds:0,weightedFixtures:0,weightedVariance:0,subsetMoments:0,tupleFixtures:0,tupleComparisons:0};
function freqMask(ps){let s=ps.concat(ps.map(p=>-p));return new Set(s.concat(s.flatMap(p=>s.map(q=>p+q))).filter(x=>x!==0))}
function goodRows(U,ps){let T=freqMask(ps);return U.filter(i=>!U.some(j=>T.has(i-j)))}
function checkLower(var0,a,b){
 // var0 >= (sqrt(a)-sqrt(b))_+²
 if(le(a,b))return le(z,var0);
 let x=sub(add(a,b),var0);
 return le(x,z)||le(sq(x),mul(q(4),mul(a,b)));
}
for(let seed=1;seed<=72;seed++){
 let J=1+seed%4, p=3+seed%9, ps=seed%3===0?[p,p+2,p+5]:seed%3===1?[p]:[p,p+4];
 let a=Array.from({length:1+seed%8},(_,i)=>q(i===0?1:((i+seed)%3?0:((i*seed)%5)-2),i===0?1:4));
 let N=a.length+J-2, C=Array.from({length:N+1},(_,i)=>Array.from({length:J},(_,j)=>i-j>=0&&i-j<a.length?a[i-j]:z));
 let G=mm(tr(C),C),Gi=inv(G),P=mm(mm(C,Gi),tr(C));
 let U=C.map((r,i)=>r.some(x=>!isz(x))?i:-1).filter(i=>i>=0&&i<=Math.max(J-1,N-seed%3));
 let good=goodRows(U,ps),tau=sub(q(J),sum(good.map(i=>P[i][i])));
 let v=ps.map((p,i)=>q((seed+i)%2===0?1:-2,3+i));
 let L=mul(q(2),sum(v.map(a=>q(abs(a[0]),a[1])))),sigma2=mul(q(2),sum(v.map(sq)));
 function coeff(n){let j=ps.indexOf(Math.abs(n));return j===-1?z:v[j]}
 function coeff2(n){return sum(ps.concat(ps.map(p=>-p)).map(p=>mul(coeff(p),coeff(n-p))))}
 for(let i of good)for(let j of good){assert(isz(coeff(i-j)),"first mask");assert(eq(coeff2(i-j),i===j?sigma2:z),"second mask");count.maskEntries+=2}
 let maxp=Math.max(...ps),XC=Array.from({length:N+2*maxp+1},(_,u)=>Array.from({length:J},(_,j)=>sum(C.map((r,i)=>mul(coeff(u-maxp-i),r[j])))));
 let CXC=mm(tr(C),XC.slice(maxp,maxp+N+1)),CX2C=mm(tr(XC),XC);
 let M=mm(Gi,CXC),variance=sub(trace(mm(Gi,CX2C)),trace(mm(M,M)));
 assert(checkLower(variance,mul(sigma2,sub(q(J),tau)),mul(q(4),mul(sq(L),tau))),"sharp variance");count.varianceBounds++;
 assert(checkLower(variance,mul(sigma2,sub(q(J),tau)),mul(q(8*ps.length),mul(sigma2,tau))),"relative variance");count.relativeBounds++;
 count.fourierFixtures++;
}
function combinations(n,k){let out=[];function walk(start,a){if(a.length===k){out.push(a);return}for(let i=start;i<n;i++)walk(i+1,a.concat(i))}walk(0,[]);return out}
for(let seed=1;seed<=48;seed++){
 let n=5+seed%3,J=1+seed%3,C=Array.from({length:n},(_,i)=>Array.from({length:J},(_,j)=>q(i<J?(i===j?1:0):((seed+i*3+j*5)%7)-3, i<J?1:3)));
 let x=Array.from({length:n},(_,i)=>q((seed+i*3)%9-4,2)),w=Array.from({length:n},(_,i)=>q(1+(seed+i*5)%7,4));
 function stats(weights){let G=mm(tr(C),scaleRows(C,weights)),Gi=inv(G),A=mm(Gi,mm(tr(C),scaleRows(C,weights.map((v,i)=>mul(v,x[i]))))),B=mm(Gi,mm(tr(C),scaleRows(C,weights.map((v,i)=>mul(v,sq(x[i]))))));return {variance:sub(trace(B),trace(mm(A,A))),mean:trace(A),det:det(G)}}
 let a=stats(Array(n).fill(o)),b=stats(w),wmin=w.reduce((a,b)=>le(a,b)?a:b),wmax=w.reduce((a,b)=>le(a,b)?b:a);
 assert(le(mul(div(wmin,wmax),a.variance),b.variance),"weighted least squares");count.weightedVariance++;
 let W=z,M=z,S=z;for(let I of combinations(n,J)){let wt=mul(sq(det(I.map(i=>C[i]))),I.map(i=>w[i]).reduce(mul,o)),val=sum(I.map(i=>x[i]));W=add(W,wt);M=add(M,mul(wt,val));S=add(S,mul(wt,sq(val)))}
 assert(eq(W,b.det)&&eq(div(M,W),b.mean)&&eq(sub(div(S,W),sq(div(M,W))),b.variance),"subset moment variance");count.subsetMoments+=3;count.weightedFixtures++;
}
for(let seed=1;seed<=32;seed++){
 let d=3+seed%5,k=1+seed%3,U=Array.from({length:2*d+1},(_,i)=>i).filter(i=>(i*seed+i*i)%5!==0);if(!U.length)U=[0];
 let weights=U.map((i,j)=>q(j+1)),J=sum(weights),mean=z,dupes=0,total=0;
 function walk(ps){if(ps.length<k){for(let p=d;p<2*d;p++)walk(ps.concat(p));return}
 let good=new Set(goodRows(U,ps));mean=add(mean,sum(U.map((i,j)=>good.has(i)?z:weights[j])));if(new Set(ps).size<ps.length)dupes++;total++;count.tupleComparisons++}
 walk([]);let delta=div(mean,mul(q(total),J));
 assert(le(delta,q(6*k*k*(U.length-1),d)),"tuple mean");
 assert(le(q(dupes,total),q(k*(k-1),2*d)),"duplicate bound");count.tupleFixtures++;
}
return count;
}
console.log(JSON.stringify(replay()));
