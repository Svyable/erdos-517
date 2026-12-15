// Finite algebra only; does not certify the analytic theorem.
function run(){
const assert=(p,msg)=>{if(!p)throw Error(msg)};
const abs=x=>x<0n?-x:x;
const choose=(n,k)=>{let a=1n;for(let i=1;i<=k;i++)a=a*BigInt(n-i+1)/BigInt(i);return a};
let recurrence=0, center=0, jets=0, late=0;
for(let k=1;k<=8;k++){
 const L=16*k;
 for(let mask=0;mask<2**k;mask++){
  const roots=Array.from({length:k},(_,j)=>(mask>>j&1)?1n:-1n);
  let d=[1n];
  for(const r of roots){let e=Array(d.length+1).fill(0n);for(let j=0;j<d.length;j++){e[j]+=d[j];e[j+1]-=r*d[j]}d=e}
  const u=[1n];for(let n=1;n<=L;n++){let v=0n;for(let i=1;i<=Math.min(n,k);i++)v-=d[i]*u[n-i];u.push(v)}
  const q=Array.from({length:k},(_,i)=>{let v=0n;for(let j=i;j<k;j++)v+=d[j-i]*u[L-j];return v});
  assert(q.reduce((x,y)=>x+abs(y),0n)<=512n**BigInt(k),"envelope");
  for(const r of roots){assert(q.reduce((v,x,i)=>v+x*r**BigInt(i),0n)===r**BigInt(L),"recurrence");recurrence++}
 }
}
for(let a=-6;a<=6;a++)for(let b=-6;b<=6;b++)for(let s=0;s<=14;s++)for(let t=s;t<=14;t++){
 const m=x=>Math.max(a+s*x,b+t*x), mid=m(0), left=m(-2),right=m(2), ell=Math.round((right-left)/4);
 const C=Math.max(left+2*ell-mid,right-2*ell-mid);
 assert(C>=0&&m(-1)+ell>=mid-C/2,"center interpolation");
 for(const shift of [0,1,50,1000]){
  const shifted=x=>m(x)+shift*x;
  const e=Math.round((shifted(2)-shifted(-2))/4);
  assert(e===ell+shift&&Math.max(shifted(-2)+2*e-mid,shifted(2)-2*e-mid)===C,"shift invariance");center++
 }
}
const gcd=(a,b)=>b?gcd(b,a%b):a;
for(let p=2;p<=9;p++)for(let q=p+1;q<=4*p+3;q++)if(gcd(p,q)===1){
 const N=2*p*q+5;
 const f=[1n];for(let n=1;n<=N;n++)f[n]=f[n-1]*BigInt(n);
 const coeff=[1n];
 for(let n=1;n<=N;n++){
  let v=0n;for(const d of [p,q])if(n>=d)v+=BigInt(d)*f[n-1]/f[n-d]*coeff[n-d];coeff[n]=v;
  const expected=Array.from({length:Math.floor(n/q)+1},(_,j)=>j).some(j=>(n-j*q)%p===0);
  assert((v!==0n)===expected,"actual exponential jet");jets++
 }
 for(let a=0;a<p;a++){const j=Array.from({length:p},(_,i)=>i).find(i=>i*q%p===a), m=(j*q-a)/p;for(let k=0;k<=Math.floor((N-a)/p);k++){assert((coeff[a+p*k]!==0n)===(k>=m),"centered lane");late++}}
}
return {recurrence,center,jets,late};
}
console.log(JSON.stringify(run()));
