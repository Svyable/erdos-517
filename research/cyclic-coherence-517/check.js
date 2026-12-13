'use strict';
function check(){
 const count={product:0,gridMoment:0,primeGap:0,l1:0,incidence:0};
 function assert(c){if(!c)throw Error("exact identity failed")}
 function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
 function prime(n){if(n<2)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true}
 function mod(x,p){return ((x%p)+p)%p}
 function pow(x,n,p){let a=1;while(n){if(n%2)a=a*x%p;x=x*x%p;n=Math.floor(n/2)}return a}
 for(let q=2;q<=40;q++){
  let p=q+1;while(!prime(p))p+=q;
  let z=2;while(pow(z,q,p)!==1||Array.from({length:q-1},(_,i)=>i+1).some(i=>pow(z,i,p)===1))z++;
  assert(z<p);
  for(let d=1;d<=3*q;d++){
   const g=gcd(q,d),h=q/g;
   for(let x=0;x<Math.min(p,13);x++){
    let prod=1;for(let l=0;l<q;l++)prod=mod(prod*(1-x*pow(z,d*l,p)),p);
    assert(prod===pow(mod(1-pow(x,h,p),p),g,p));count.product++;
   }
   let sum=0;for(let l=0;l<q;l++)sum=mod(sum+pow(z,d*l,p),p);
   assert(sum===(d%q===0?q%p:0));count.gridMoment++;
   if(prime(q)&&d%q!==0){
    let prod=1;for(let l=1;l<q;l++)prod=mod(prod*(1-pow(z,d*l,p)),p);
    assert(prod===q%p);count.primeGap++;
   }
  }
  for(let t=0;t<30;t++){
   const u=Array.from({length:q},(_,i)=>((i*i*17+i*t*13+t*t*7)%41)-20);
   const sum=u.reduce((a,b)=>a+b,0),W=u.reduce((a,b)=>a+Math.abs(q*b-sum),0);
   for(let s=2;s<=Math.min(q,8);s++){
    let A=0;for(let l=1;l<q;l++)for(let i=0;i<q;i++){let v=0;for(let j=1;j<s;j++)v=Math.max(v,u[(i+j*l)%q]-u[i]);A+=v}
    assert(2*A>=W&&2*q*A<=s*(q-1)*W);count.l1++;
   }
  }
 }
 for(let N=2;N<=45;N++)for(let B=1;B<=7;B++){
  for(let m=1;m<=B*N;m++){
   let c=0;for(let q=N;q<=2*N;q++)if(m%q===0)c++;
   assert(c<=B);count.incidence++;
  }
 }
 return count;
}
console.log(JSON.stringify(check()));
