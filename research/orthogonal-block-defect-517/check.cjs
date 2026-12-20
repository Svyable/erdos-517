// Exact finite regression; not an analytic or kernel certificate.
"use strict";
let checks=0;
function ck(v){if(!v)throw new Error("check "+checks);++checks;}
let seed=517146n;
function rnd(n){seed=(1664525n*seed+1013904223n)%4294967296n;return Number(seed%BigInt(n));}
const sq=x=>x*x;
const sum=a=>a.reduce((s,x)=>s+x,0n);
const norm=a=>sum(a.map(sq));
for(let trial=0;trial<350;trial++){
  const d=5+rnd(70),a=Array.from({length:d+1},()=>rnd(4)?0n:BigInt(rnd(11)-5)),b=Array.from({length:d+1},()=>rnd(4)?0n:BigInt(rnd(11)-5));
  if(norm(a)===0n)a[0]=1n;if(norm(b)===0n)b[d]=1n;
  const h=Array.from({length:2*d+1},(_,i)=>{let l=i-d;return sum(b.map((x,j)=>j+l>=0&&j+l<=d?x*a[j+l]:0n));});
  const ka=BigInt(a.filter(x=>x!==0n).length),kb=BigInt(b.filter(x=>x!==0n).length);
  ck(norm(h)<=(ka<kb?ka:kb)*norm(a)*norm(b));
  const N=1+rnd(d+1);let total=0n,weighted=0n;
  for(let m=N;m<=2*N;m++)total+=sum(h.map((x,i)=>i!==d&&(i-d)%m===0?sq(x):0n));
  for(let l=-d;l<=d;l++)if(l){let mult=0;for(let m=N;m<=2*N;m++)if(l%m===0)mult++;ck(mult<=Math.floor(d/N));weighted+=BigInt(mult)*sq(h[l+d]);}
  ck(total===weighted);ck(total<=BigInt(Math.floor(d/N))*(norm(h)-sq(h[d])));
}
for(let trial=0;trial<500;trial++){
  const n=2*(1+rnd(20)), b=Array.from({length:n},()=>BigInt(rnd(9)-4)), t=Array(n).fill(0n);
  if(norm(b)===0n)b[0]=1n;
  for(let i=0;i<n;i+=2){let c=BigInt(rnd(9)-4);t[i]=c*b[i+1];t[i+1]=-c*b[i];}
  const q=b.map((x,i)=>x+t[i]),B=norm(b),Q=norm(q);
  ck(sum(q.map((x,i)=>x*b[i]))===B);ck(Q===B+norm(t));
  const A=b.map((x,i)=>x!==0n&&4n*sq(q[i])>=sq(x)),count=BigInt(A.filter(Boolean).length),mass=sum(b.map((x,i)=>A[i]?sq(x):0n)),fourth=sum(b.map(x=>sq(sq(x)))),max=b.map(sq).reduce((x,y)=>x>y?x:y);
  ck(4n*mass*Q>=sq(B));ck(sq(mass)<=count*fourth);
  ck(4n*count*max*Q>=sq(B));ck(16n*count*fourth*sq(Q)>=sq(sq(B)));
  const y=Array.from({length:n},()=>BigInt(rnd(41)-20)),S=sum(y),N=BigInt(n),z=y.map(v=>N*v-S),V=norm(z),D=1n+BigInt(rnd(100)),c=BigInt(z.filter(v=>v>=D).length);
  ck(c*(V+N*sq(D))<=N*V);
}
for(let k=1;k<=100;k++){
  const K=BigInt(k),c=Array.from({length:2*k-1},(_,i)=>BigInt(i<k?i+1:2*k-1-i));
  ck(3n*norm(c)===K*(2n*K*K+1n));
  for(let l=2;l<=60;l++){
    const L=BigInt(l),t=L**4n,W=L**3n*K**3n,H=2n*L**2n*K**2n,S2=K*(K+1n)*(2n*K+1n)/6n;
    ck(H*H>=4n*t*S2);ck(W*W>=2n*t*S2);
    ck(sq(t*S2)*L**4n*K**6n<=W**4n);
  }
}
console.log("ORTHOGONAL_BLOCK_EXACT_PASS",checks);
