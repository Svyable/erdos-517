'use strict';
function replay(){
 const abs=x=>x<0n?-x:x,gcd=(a,b)=>b===0n?abs(a):gcd(b,a%b);
 const R=(a,b=1n)=>{if(!b)throw Error("zero");if(b<0n){a=-a;b=-b}const g=gcd(a,b);return[a/g,b/g]};
 const add=(a,b)=>R(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]),div=(a,b)=>R(a[0]*b[1],a[1]*b[0]),neg=a=>R(-a[0],a[1]),le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a),pow=(a,n)=>R(a[0]**BigInt(n),a[1]**BigInt(n));
 const one=R(1n),zero=R(0n),check=(p,msg)=>{if(!p)throw Error(msg)};
 let near=0,far=0,weights=0,moments=0,atoms=0,counts=0,tail=0;
 for(let s=1;s<=120;s++){
  let horizontal=new Map([[0,one]]),atom=one;
  for(let j=0;j<s%7;j++){
   const a=R(BigInt((s+3*j)%19+1),BigInt((s+5*j)%13+1)),p=div(one,add(one,a)),q=mul(a,p);
   check(eq(add(mul(neg(a),p),q),zero),"near root");near++;
   check(eq(add(p,q),one)&&le(zero,p)&&le(zero,q),"near weights");weights++;
   const next=new Map();for(const [x,w] of horizontal){for(const [v,f] of [[x,q],[x-1,p]])next.set(v,add(next.get(v)||zero,mul(w,f)))}
   horizontal=next;atom=mul(atom,q);
   check(eq(horizontal.get(0),atom),"inward zero atom");atoms++;
  }
  let vertical=new Map([[0,one]]),V=zero;
  for(let j=0;j<1+s%6;j++){
   const t=1+(s+3*j)%9,C=R(BigInt((s+j)%17+1)),p=div(one,mul(R(2n),add(one,C))),q=div(C,add(one,C));
   check(eq(add(q,mul(R(2n),mul(p,neg(C)))),zero),"far root");far++;
   check(eq(add(q,mul(R(2n),p)),one)&&le(zero,q)&&le(zero,p),"far weights");weights++;
   let next=new Map();
   for(const [x,w] of vertical)for(const [v,f] of [[x,q],[x-t,p],[x+t,p]])next.set(v,add(next.get(v)||zero,mul(w,f)));
   vertical=next;V=add(V,R(BigInt(t*t)));
   const moment=m=>{let z=zero;for(const [x,w] of vertical)z=add(z,mul(w,R(BigInt(x)**BigInt(m))));return z};
   check(eq(moment(0),one),"mass");weights++;
   let df=1n;
   for(let n=1;n<=6;n++){df*=BigInt(2*n-1);check(eq(moment(2*n-1),zero),"symmetry");check(le(moment(2*n),mul(R(df),pow(V,n))),"gaussian moment");moments+=2}
  }
  for(let y=1;y<=9;y++){
   const c=R(BigInt(s%11-5),2n),Y=R(BigInt(y));let sigma=zero,vy=zero,k=0;
   for(let n=0;n<=s%20+6;n++)if((n+s)%3!==0){
    const d=add(R(BigInt(n)),neg(c)),d2=mul(d,d),y2=mul(Y,Y);
    sigma=add(sigma,div(mul(R(2n),Y),add(y2,d2)));
    if(le(d2,y2))k++;else vy=add(vy,div(Y,d2));
   }
   check(le(R(BigInt(k)),mul(Y,sigma)),"near count");check(le(vy,sigma),"far variance");counts+=2;
  }
 }
 // Completion of the square in the optimized exponential Markov exponent.
 for(let y=1n;y<=12n;y++)for(let v=1n;v<=12n;v++)for(let d=y*v;d<=y*v+5n;d++){
  const Y=R(y),V=R(v),D=R(d),s=div(D,V);
  const lhs=add(mul(mul(pow(s,2),V),R(1n,2n)),neg(mul(add(s,neg(Y)),D)));
  const rhs=add(mul(Y,D),neg(div(pow(D,2),mul(R(2n),V))));
  check(eq(lhs,rhs)&&le(Y,s),"tilted Markov exponent");tail++;
 }
 return{near,far,weights,moments,atoms,counts,tail};
}
console.log(JSON.stringify(replay()));
