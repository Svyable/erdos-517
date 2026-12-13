"use strict";
function runChecks(){
 const abs=x=>x<0n?-x:x;
 function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a||1n}
 function Q(a,b=1n){if(b===0n)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]}
 const add=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),le=(x,y)=>x[0]*y[1]<=y[0]*x[1],eq=(x,y)=>le(x,y)&&le(y,x);
 const need=(x,m)=>{if(!x)throw Error(m)};
 function det(M){let n=M.length;if(!n)return 1n;let a=M.map(r=>r.slice()),d=1n,sign=1n;for(let j=0;j<n-1;j++){let i=j;while(i<n&&a[i][j]===0n)i++;if(i===n)return 0n;if(i!==j){[a[i],a[j]]=[a[j],a[i]];sign=-sign}let p=a[j][j];for(let h=j+1;h<n;h++){for(let l=j+1;l<n;l++){let x=a[h][l]*p-a[h][j]*a[j][l];need(x%d===0n,"Bareiss division");a[h][l]=x/d}a[h][j]=0n}d=p}return sign*a[n-1][n-1]}
 function gram(X,Y=X){return Array.from({length:X[0].length},(_,i)=>Array.from({length:Y[0].length},(_,j)=>X.reduce((a,r,h)=>a+r[i]*Y[h][j],0n)))}
 function subs(n,k){let a=[];function go(b,t){if(t.length===k){a.push(t);return}for(let i=b;i<=n-k+t.length;i++)go(i+1,[...t,i])}go(0,[]);return a}
 function bin(n,k){if(k<0||k>n)return 0n;let b=1n;for(let i=1;i<=k;i++)b=b*BigInt(n-i+1)/BigInt(i);return b}
 function had(i,j){let x=i&j,v=1n;while(x){if(x&1)v=-v;x>>=1}return v}
 let stats={normalization:0,mean:0,residual:0,variance:0,localIdentity:0,sharpK1:0,zeroFull:0};
 for(let q of [2,4,8])for(let k=1;k<q;k++)for(let tail of subs(q-1,k-1)){
   let cols=[0,...tail.map(i=>i+1)],unused=Array.from({length:q},(_,i)=>i).filter(i=>!cols.includes(i));
   let targets=unused.map(i=>[[i,1n]]);if(unused.length>=2)targets.push([[unused[0],2n],[unused[1],-3n]]);
   for(let target of targets)for(let s=k;s<=q;s++){
     let mass=0n,augSum=0n,mean=0n,variance=Q(0n);
     const norm=target.reduce((x,t)=>x+t[1]**2n,0n);
     const denom=bin(q-k,s-k)*BigInt(q)**BigInt(k);
     for(let J of subs(q,s)){
       let X=J.map(i=>cols.map(j=>had(i,j))),v=J.map(i=>target.reduce((x,[j,c])=>x+c*had(i,j),0n));
       let Y=X.map((r,i)=>[v[i],...r.slice(1)]),Z=X.map((r,i)=>[...r,v[i]]);
       let A=gram(X),D=det(A),B=det(A.slice(1).map(r=>r.slice(1))),a=det(gram(Z)),w=det(gram(Y));
       mass+=D;augSum+=a;
       if(D===0n){need(a===0n,"singular augmented");continue}
       let c=det(gram(X,Y));mean+=c;variance=add(variance,Q(c*c,D));
       need(D*w===c*c+B*a,"replacement determinant identity");
       need(D<=BigInt(s)*B&&a>=0n,"inverse diagonal");
       need(le(Q(c*c,D),add(Q(w),Q(-a,BigInt(s)))),"local residual charge");stats.localIdentity++;
     }
     need(mass===denom,"normalization");stats.normalization++;
     need(mean===0n,"unbiased");stats.mean++;
     need(augSum===bin(q-k-1,s-k-1)*BigInt(q)**BigInt(k+1)*norm,"augmented mass");stats.residual++;
     let actual=Q(variance[0],variance[1]*denom),bound=Q(BigInt(k*(q-s))*norm,BigInt(s*(q-k)));
     need(le(actual,bound),"oversampling variance");stats.variance++;
     if(k===1){need(eq(actual,bound),"sharp constant-only");stats.sharpK1++}
     if(s===q){need(eq(actual,Q(0n)),"full frame");stats.zeroFull++}
   }
 }
 return stats;
}
console.log("PASS",JSON.stringify(runChecks()));
