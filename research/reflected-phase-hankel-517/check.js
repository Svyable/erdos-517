// Exact BigInt finite-core tests; not a Lean or analytic proof.
function check(){
 const abs=x=>x<0n?-x:x; function gcd(a,b){a=abs(a);while(b){let t=a%b;a=b;b=t}return a||1n}
 const f=(a,b=1n)=>{if(b<=0n)throw Error("bad denominator");let g=gcd(a,b);return [a/g,b/g]};
 const add=(x,y)=>f(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);
 const mul=(x,y)=>f(x[0]*y[0],x[1]*y[1]);
 const le=(x,y)=>x[0]*y[1]<=y[0]*x[1];
 const eq=(x,y)=>le(x,y)&&le(y,x);
 let count={cyclic:0,convolution:0,cutoff:0,band:0};
 const ok=(b,k)=>{if(!b)throw Error(k);count[k]++};
 for(let q=2;q<=48;q++)for(let k=0;k<=130;k++){
   let Q=BigInt(q),K=BigInt(k),s=K%Q;
   let counts=Array(q).fill(0n);for(let j=0;j<k;j++)counts[j%q]++;
   let pairs=counts.reduce((a,b)=>a+b*b,0n);
   let w=f(Q*pairs-K*K,Q);
   ok(eq(w,f(s*(Q-s),Q)),"cyclic");
   ok(le(f(0n),w)&&le(w,f(K)),"cyclic");
   if(q>=2*k)ok(le(f(K,2n),w),"cyclic");
 }
 const norm=z=>z[0]*z[0]+z[1]*z[1];
 let state=123456789; const rand=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state};
 function conv(a){
   let S=a.map((z,i)=>norm(z)?i:-1).filter(i=>i>=0);
   let c=Array.from({length:2*a.length-1},()=>[0n,0n]),r=Array(c.length).fill(0n),v=Array(c.length).fill(0n);
   for(let n of S)for(let m of S){
      const [x,y]=a[n],[u,w]=a[m],k=n+m;
      c[k][0]+=x*u-y*w;c[k][1]+=x*w+y*u;r[k]++;v[k]+=norm(a[n])*norm(a[m]);
   }
   let D=f(0n),B=f(0n);for(let k=1;k<c.length;k++){
     ok(norm(c[k])<=r[k]*v[k],"convolution");
     D=add(D,f(norm(c[k]),BigInt(k)));B=add(B,f(r[k]*v[k],BigInt(k)));
   }
   ok(le(D,B),"convolution");return {D,B,S,c,r,v};
 }
 for(let trial=0;trial<320;trial++){
   const len=1+rand()%53;
   let a=Array.from({length:len},()=>rand()%5<2?[BigInt(rand()%13)-6n,BigInt(rand()%11)-5n]:[0n,0n]);
   if(!a.some(z=>norm(z)))a[0]=[1n,0n];
   let {D,B,S}=conv(a),E=a.reduce((s,z)=>s+norm(z),0n);
   for(let K of [1,2,5,10,20,50,100]){
     let delta=f(0n);for(let j=K;j<=Math.max(K,len-1);j++){
       let candidate=f(BigInt(S.filter(n=>n<=j).length),BigInt(j+1));
       if(le(delta,candidate))delta=candidate;
     }
     let low=a.slice(0,K).reduce((s,z)=>s+norm(z),0n);
     let rhs=add(mul(f(E*E*BigInt(K+1),BigInt(K)),delta),f(2n*low*low));
     ok(le(B,rhs)&&le(D,rhs),"cutoff");
     let b=a.map((z,n)=>2*n>=K&&n<=2*K?z:[0n,0n]);
     let v=conv(b);
     let EI=b.reduce((s,z)=>s+norm(z),0n);
     ok(le(v.D,mul(f(EI*EI*BigInt(K+1),BigInt(K)),delta)),"band");
   }
 }
 return count;
}
console.log(JSON.stringify(check()));
