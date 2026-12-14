"use strict";
function run(){
  const counts={gramGraph:0,rectangleProduct:0,minorCoefficients:0,radialCutoff:0,dualGraph:0,supportMask:0,outerTail:0,additiveBasis:0,bareiss:0};
  const ok=(x,k)=>{if(!x)throw new Error(k+" failed at "+JSON.stringify(counts));counts[k]++};
  function det(A){let n=A.length;if(!n)return 1n;let B=A.map(r=>r.slice()),sgn=1n,prev=1n;for(let k=0;k<n-1;k++){if(B[k][k]===0n){let i=k+1;while(i<n&&B[i][k]===0n)i++;if(i===n)return 0n;[B[k],B[i]]=[B[i],B[k]];sgn=-sgn}let p=B[k][k];for(let i=k+1;i<n;i++){for(let j=k+1;j<n;j++){let v=B[i][j]*p-B[i][k]*B[k][j];ok(v%prev===0n,"bareiss");B[i][j]=v/prev}B[i][k]=0n}prev=p}return sgn*B[n-1][n-1]}
  const sum=a=>a.reduce((x,y)=>x+y,0);
  const range=n=>Array.from({length:n},(_,i)=>i);
  const cut=(A,k,j)=>A.slice(0,k).map(r=>r.slice(0,j));
  function dgram(A,j){return det(range(j).map(i=>range(j).map(l=>A.reduce((s,r)=>s+r[i]*r[l],i===l?1n:0n))))}
  function gram(A,j){return det(range(j).map(i=>range(j).map(l=>A.reduce((s,r)=>s+r[i]*r[l],0n))))}
  function subsets(n,l){let o=[];function go(a,s){if(a.length===l){o.push(a);return}for(let i=s;i<=n-(l-a.length);i++)go([...a,i],i+1)}go([],0);return o}
  function poly(A,k,j){let P=new Map([[0,1n]]);for(let l=1;l<=Math.min(k,j);l++)for(const I of subsets(k,l))for(const J of subsets(j,l)){let v=det(I.map(i=>J.map(j=>A[i][j])));let n=sum(I)+sum(J)+l;P.set(n,(P.get(n)||0n)+v*v)}return P}
  function at(P,x){let s=0n;for(const [n,v] of P)s+=v*x**BigInt(2*n);return s}
  let seed=17;function rand(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed}
  for(let z=0;z<72;z++){const m=2+rand()%4,n=2+rand()%4,A=range(m).map(()=>range(n).map(()=>BigInt(rand()%7)-3n));const D=dgram(A,n),P=poly(A,m,n);ok(at(P,1n)===D,"minorCoefficients");for(let k=0;k<=m;k++)for(let j=0;j<=n;j++){let B=poly(A,k,j),D0=dgram(cut(A,k,j),j),DJ=dgram(cut(A,m,j),j),DK=dgram(cut(A,k,n),n);ok(D*D0>=DJ*DK,"rectangleProduct");ok(at(B,1n)===D0,"minorCoefficients");for(const [l,v] of B)ok(v<=(P.get(l)||0n)&&(v===0n||l<=j*k),"minorCoefficients");ok(at(B,2n)<=2n**BigInt(2*j*k)*D,"radialCutoff")}}
  function coeff(a,n){return a[n]||0n}
  function inv(a,N){let v=[1n];for(let n=1;n<=N;n++){let b=0n;for(let i=1;i<=n;i++)b+=coeff(a,i)*v[n-i];v.push(-b)}return v}
  function graph(a,v,k,s){let b=0n;for(let m=0;m<s;m++)b+=coeff(a,k+s-m)*coeff(v,m);return b}
  for(let z=0;z<120;z++){const M=3+rand()%5,a=[1n,...range(M).map(()=>BigInt(rand()%5)-2n)],v=inv(a,M+8);const S=range(M+1).filter(n=>a[n]!==0n);let mask=new Set([0]);for(let j=1;j<=4;j++){mask=new Set([...mask].flatMap(l=>S.map(n=>l+n)));const R=range(M).map(k=>range(j).map(s=>graph(a,v,k,s+1)));for(let k=0;k<M;k++)for(let s=1;s<=j;s++)ok(graph(a,v,k,s)===-graph(v,a,s-1,k+1),"dualGraph");const P=poly(R,M,j);for(const [l,c] of P)ok(c===0n||mask.has(l),"supportMask");for(const x of [1n,2n]){const T=range(M+j).map(k=>range(j).map(i=>k>=i?coeff(a,k-i)*x**BigInt(k-i):0n));ok(gram(T,j)===at(P,x),"gramGraph")}}}
  for(let z=0;z<160;z++){const t=range(3+rand()%9).map(()=>BigInt(rand()%11)-5n);const f=range(t.length+1).map(n=>2n*coeff(t,n-1)-coeff(t,n));const o=range(t.length+1).map(n=>2n*coeff(t,n)-coeff(t,n-1));for(let K=0;K<f.length;K++){let F=0n,O=0n;for(let n=K+1;n<f.length;n++){F+=BigInt(n-K)*f[n]*f[n];O+=BigInt(n-K)*o[n]*o[n]}ok(O<=F,"outerTail")}}
  for(let n=0;n<4096;n++){let a=n&0x555,b=n&0xaaa;ok(a+b===n&&(a&0xaaa)===0&&(b&0x555)===0,"additiveBasis")}
  return counts;
}
console.log(JSON.stringify(run(), null, 2));
