"use strict";
function check(){
let seed=517n, checks={gram:0,pencil:0,commutator:0,residue:0};
const rand=n=>{seed=(seed*1664525n+1013904223n)%4294967296n;return Number(seed%BigInt(n))};
function ok(v,k){if(!v)throw new Error(k+" failed "+JSON.stringify(checks));checks[k]++}
const sum=a=>a.reduce((x,y)=>x+y,0n);
const at=(a,n)=>n>=0&&n<a.length?a[n]:0n;
function inertia(M){M=M.map(r=>r.slice());let pos=0,neg=0,zero=0;
while(M.length){let n=M.length,i=M.findIndex((r,i)=>r[i]!==0n);
if(i<0){let pair=null;for(let j=0;j<n&&!pair;j++)for(let k=j+1;k<n;k++)if(M[j][k]!==0n){pair=[j,k];break}
if(!pair){zero+=n;break}
let [j,k]=pair;for(let l=0;l<n;l++)M[j][l]+=M[k][l];for(let l=0;l<n;l++)M[l][j]+=M[l][k];i=j;
}
if(i!==0){[M[0],M[i]]=[M[i],M[0]];for(let r of M)[r[0],r[i]]=[r[i],r[0]]}
let a=M[0][0],s=a>0n?1n:-1n;if(s>0n)pos++;else neg++;
M=Array.from({length:n-1},(_,j)=>Array.from({length:n-1},(_,k)=>s*(a*M[j+1][k+1]-M[j+1][0]*M[0][k+1])));
}return [pos,neg,zero]}
for(let it=0;it<240;it++){
const f=Array.from({length:1+rand(18)},()=>rand(3)===0?0n:BigInt(rand(9)-4));if(!f.some(x=>x!==0n))f[0]=1n;
const E=sum(f.map(x=>x*x));
for(let J=1;J<=9;J++){
const A=Array.from({length:J},(_,i)=>Array.from({length:J},(_,j)=>sum(f.map((v,n)=>v*at(f,n+Math.abs(i-j))))));
const B=Array.from({length:J},(_,i)=>Array.from({length:J},(_,j)=>sum(Array.from({length:J},(_,k)=>at(f,i-k)*at(f,j-k)))));
const trB=sum(B.map((r,i)=>r[i])), trA2=sum(A.flat().map(x=>x*x));
ok(sum(A.map((r,i)=>r[i]))===BigInt(J)*E,"gram");
ok(trB===sum(f.map((v,n)=>n<J?BigInt(J-n)*v*v:0n)),"gram");
ok(trA2===BigInt(J)*E*E+2n*sum(Array.from({length:J-1},(_,i)=>BigInt(J-i-1)*A[0][i+1]**2n)),"gram");
ok(inertia(A)[0]===J,"gram");
ok(inertia(A.map((r,i)=>r.map((v,j)=>v-B[i][j])))[1]===0,"gram");
for(let den of [2n,3n,5n,17n,101n]){
let [pos,neg,zero]=inertia(B.map((r,i)=>r.map((v,j)=>den*v-A[i][j])));
ok(pos+neg+zero===J,"pencil");
let rhs=BigInt(J)*E-den*trB;
if(rhs>0n)ok(BigInt(neg+zero)*trA2>=rhs*rhs,"pencil");
}
}
}
for(let it=0;it<160;it++){
const h=Array.from({length:1+rand(12)},()=>BigInt(rand(11)-5));
for(let N=1;N<=16;N++){
let tr=0n;
for(let j=0;j<N;j++){let ba=sum(h.map(x=>x*x));let ab=sum(h.map((x,n)=>n<=j?x*x:0n));tr+=ba-ab;}
ok(tr===sum(h.map((x,n)=>BigInt(Math.min(n,N))*x*x)),"commutator");
}
}
for(let p=1;p<=29;p++)for(let i=0;i<p;i++)for(let j=0;j<p;j++)for(let a=0;a<3;a++)for(let b=0;b<3;b++){
let k=p*a+i+p*b+j+1;
ok((k%p===0)===(i+j+1===p),"residue");if(k%p===0)ok(k/p===a+b+1,"residue");
}
return checks;
}
console.log(JSON.stringify(check()));
