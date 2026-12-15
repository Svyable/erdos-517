// Exact finite algebra checks; not an analytic or Lean certificate.
"use strict";
function check(ok,msg){if(!ok)throw new Error(msg);}
function binom(n,k){if(k<0||k>n)return 0n;let a=1n;for(let i=1;i<=k;i++)a=a*BigInt(n-i+1)/BigInt(i);return a;}
function sum(a){return a.reduce((x,y)=>x+y,0n);}
function plus(x){return x>0n?x:0n;}
let windowChecks=0,marginalChecks=0,varianceChecks=0,convexChecks=0;
for(let m=1;m<=64;m++){
  const b=Array.from({length:2*m+1},(_,i)=>binom(2*m,i));
  const S=sum(b.map(x=>x*x));
  const D=sum(b.map((x,i)=>BigInt((i-m)**2)*x*x));
  const C=sum(b.slice(1).map((x,i)=>x*b[i]));
  check(S===binom(4*m,2*m),"window norm");
  check(D*BigInt(4*m-1)===BigInt(m*m)*S,"window derivative moment");
  check((S-C)*BigInt(4*m+2)===2n*S,"window sine moment");
  check(sum(b.map((x,i)=>BigInt(i-m)*x*x))===0n,"window reflection");
  windowChecks+=4;
  for(let q=-8;q<=8;q++){
    const moments=b.map((x,i)=>[BigInt(q+i-m),x*x]);
    check(sum(moments.map(([n,w])=>(n-BigInt(q))**2n*w))===D,"centered monomial variance");
    varianceChecks++;
  }
  for(let q=-5;q<=5;q++)for(let k=-7;k<=7;k++){
    for(const sign of [-1n,1n]){
      const plain=S*plus(sign*BigInt(q)-BigInt(k));
      const smoothed=sum(b.map((x,i)=>x*x*plus(sign*BigInt(q+i-m)-BigInt(k))));
      check(smoothed>=plain,"convex smoothing Jensen");
      check((smoothed-plain)**2n<=D*S,"Lipschitz smoothing bound");
      convexChecks+=2;
    }
  }
}
for(let m=1;m<=8;m++)for(let seed=0;seed<24;seed++){
  const b=Array.from({length:2*m+1},(_,i)=>binom(2*m,i));
  const a=Array.from({length:9},(_,i)=>BigInt(((i+3)*(seed+7)+i*i)%17-8));
  const S=sum(b.map(x=>x*x)),N=sum(a.map(x=>x*x));
  let total=0n;
  for(let n=-4-m;n<=4+m;n++){
    const c=b.map((x,i)=>{const k=n-(i-m);return k>=-4&&k<=4?x*a[k+4]:0n;});
    const corr=Array(4*m+1).fill(0n);
    for(let i=0;i<c.length;i++)for(let j=0;j<c.length;j++)corr[i-j+2*m]+=c[i]*c[j];
    const marginal=sum(b.map((x,i)=>{const k=n-(i-m);return k>=-4&&k<=4?x*x*a[k+4]**2n:0n;}));
    check(corr[2*m]===marginal,"joint law marginal");
    check(corr.every((v,i)=>v===corr[4*m-i]),"autocorrelation reflection");
    total+=marginal;marginalChecks+=2;
  }
  check(total===S*N,"total mass");marginalChecks++;
}
check(plus(0n-1n)<plus(2n-1n),"noncentered window counterexample");
console.log(JSON.stringify({windowChecks,marginalChecks,varianceChecks,convexChecks,asymmetricControl:1}));
