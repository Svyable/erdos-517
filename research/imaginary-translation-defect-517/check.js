'use strict';
function replay(){
 const abs=x=>x<0n?-x:x, gcd=(a,b)=>b===0n?abs(a):gcd(b,a%b);
 const R=(a,b=1n)=>{if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return[a/g,b/g]};
 const A=(a,b)=>R(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),M=(a,b)=>R(a[0]*b[0],a[1]*b[1]),N=a=>[-a[0],a[1]],S=(a,b)=>A(a,N(b)),D=(a,b)=>R(a[0]*b[1],a[1]*b[0]),P=(a,k)=>R(a[0]**BigInt(k),a[1]**BigInt(k)),B=a=>[abs(a[0]),a[1]],L=(a,b)=>a[0]*b[1]<=b[0]*a[1],E=(a,b)=>L(a,b)&&L(b,a);
 const zero=R(0n),one=R(1n),two=R(2n),four=R(4n);
 const assert=(x,msg)=>{if(!x)throw Error(msg)};
 let fixtures=0,factors=0,quadratics=0,sharpNorms=0,simpleNorms=0,lowerBounds=0,adaptive=0;
 function fixture(dist,y,far){
   let poly=[one],sigma=zero,eta=zero,sumB=zero,sumA2=zero;
   for(const m of dist){
     const beta=D(one,A(P(y,2),P(m,2))),alpha=M(M(two,y),beta);
     sigma=A(sigma,alpha);sumB=A(sumB,beta);sumA2=A(sumA2,P(alpha,2));
     eta=A(eta,L(B(m),y)?alpha:D(one,B(m)));
     assert(E(M(M(two,y),beta),alpha),"factor slope");factors++;
     assert(L(M(M(two,y),A(beta,D(P(alpha,2),two))),M(R(3n),alpha)),"quadratic upper");quadratics++;
     if(far){assert(L(D(alpha,two),M(M(two,y),S(beta,D(P(alpha,2),two)))),"quadratic lower");quadratics++}
     const out=Array.from({length:poly.length+2},()=>zero);
     for(let j=0;j<poly.length;j++){
       out[j]=A(out[j],poly[j]);out[j+1]=A(out[j+1],M(poly[j],alpha));out[j+2]=A(out[j+2],M(poly[j],beta));
     }
     poly=out;
   }
   assert(L(sigma,eta),"slope majorant");
   assert(E(S(poly[2],D(P(sigma,2),two)),S(sumB,D(sumA2,two))),"second coefficient");
   quadratics++;
   for(const delta of [M(R(5n,4n),A(sigma,eta)),M(four,eta),M(R(8n),eta)]){
     let fact=1n,norm=zero;
     const degree=poly.length-1;
     for(let j=0;j<=degree;j++){
       if(j)fact*=BigInt(j);
       const diff=B(S(M(poly[j],R(fact)),P(sigma,j)));
       norm=A(norm,D(diff,P(delta,j)));
     }
     const ratio=D(sigma,delta);
     norm=A(norm,D(P(ratio,degree+1),S(one,ratio))); // exact infinite exponential tail
     const sharp=D(M(R(3n),sigma),M(M(y,P(delta,2)),P(S(one,D(A(sigma,eta),delta)),3)));
     assert(L(norm,sharp),"full factorial norm");sharpNorms++;
     if(L(M(four,eta),delta)){
       assert(L(norm,D(M(R(24n),sigma),M(y,P(delta,2)))),"simple norm");simpleNorms++;
     }
     if(far){assert(L(D(sigma,M(M(two,y),P(delta,2))),norm),"sharp lower");lowerBounds++}
   }
   assert(L(A(P(M(four,eta),2),P(sigma,2)),M(R(17n),P(eta,2))),"adaptive square");adaptive++;
   assert(L(M(M(R(2n,3n),y),eta),D(M(y,P(M(four,eta),2)),M(R(24n),sigma))),"adaptive ratio");adaptive++;
   fixtures++;
 }
 for(let i=1;i<=180;i++){
   const support=[...new Set([0,...Array.from({length:2+i%7},(_,j)=>(i*(j+3)+j*j*5)%41+1)])];
   const y=R(BigInt(i%23+1),BigInt(i%3+1));
   for(const c of [R(BigInt(support[i%support.length])),R(BigInt(i%19-6),2n),R(BigInt(-i%11),3n)]){
     fixture(support.map(n=>S(R(BigInt(n)),c)),y,false);
   }
   fixture(Array.from({length:1+i%8},(_,j)=>M(y,R(BigInt(2+j*(1+i%3))))),y,true);
 }
 return{fixtures,factors,quadratics,sharpNorms,simpleNorms,lowerBounds,adaptive};
}
console.log(JSON.stringify(replay()));
