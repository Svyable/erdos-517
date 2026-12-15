function check(){
const assert=(b,m)=>{if(!b)throw Error(m)};
let seed=8171, fixtures=0, projections=0, good=0, locked=0;
const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
for(let trial=0;trial<600;trial++){
 const N=3+rnd(20),M=2+rnd(23),d=1+rnd(M);
 const u=Array.from({length:M+1},(_,i)=>i===0?1n:rnd(3)?0n:BigInt(rnd(13)-6));
 const v=u.map((_,i)=>i<d?0n:u[i-d]);
 const S=new Set(Array.from({length:2*N+M+1},(_,i)=>i).filter(i=>rnd(5)===0));
 const K=BigInt([...S].filter(i=>i>=N).length);
 const gram=idx=>idx.reduce(([a,b,c],i)=>[a+u[i]*u[i],b+u[i]*v[i],c+v[i]*v[i]],[0n,0n,0n]);
 const inds=u.map((_,i)=>i),[a,b,c]=gram(inds),det=a*c-b*b;
 assert(det>0n,"independent prefix shifts");
 let sum=0n,bad=0n;
 for(let q=N;q<=2*N;q++){
   const [x,y,z]=gram(inds.filter(i=>S.has(q+i)));
   const t=c*x+a*z-2n*b*y;
   assert(t>=0n&&t<=2n*det,"trace range");
   sum+=t; projections++;
   if(2n*t<=det){
      const X=a-2n*x,Y=b-2n*y,Z=c-2n*z;
      assert(X>=0n&&Z>=0n&&X*Z>=Y*Y,"half-energy PSD");good++;
   }else bad++;
 }
 assert(sum<=2n*K*det,"joint trace charge");
 assert(bad<=4n*K,"exception count");fixtures++;
}
for(let q=2;q<90;q++)for(let r=1n;r<=5n;r++){
 const h=m=>(m%2===0?-1n:1n)*r**BigInt(m);
 const w=[h(q),h(q)*r+h(q+1),h(q+1)*r];
 assert(w[1]===0n&&w[0]!==0n&&w[2]!==0n,"locked pair");
 for(let j=0;j<3;j++){
   const n=q+j;
   const full=h(n)+r*h(n-1);
   assert(full===0n&&full-w[j]===-w[j],"exact remainder cancellation");locked++;
 }
}
const N=10,M=2,S=new Set([15,16,17]),K=S.size;
let sharp=0;for(let q=N;q<=2*N;q++)sharp+=Number(S.has(q))+Number(S.has(q+1));
assert(sharp===2*K,"rank charge sharp");
return {fixtures,projections,good,locked,sharp};
}
console.log('PASS',JSON.stringify(check()));
