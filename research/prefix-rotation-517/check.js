"use strict";
function checks(){
 const add=(a,b)=>[a[0]+b[0],a[1]+b[1]], mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]], neg=a=>[-a[0],-a[1]], conj=a=>[a[0],-a[1]], norm=a=>a[0]*a[0]+a[1]*a[1], zero=[0n,0n],one=[1n,0n];
 const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1], ok=(b,s)=>{if(!b)throw Error(s)};
 function det(A){if(!A.length)return one;return A[0].reduce((v,a,j)=>add(v,mul(j%2?neg(a):a,det(A.slice(1).map(r=>r.filter((_,k)=>j!==k))))),zero)}
 function subsets(n,k,start=0){if(!k)return [[]];let out=[];for(let j=start;j<=n-k;j++)for(const t of subsets(n,k-1,j+1))out.push([j,...t]);return out}
 let stats={mass:0,mixed:0,energy:0,sharp:0,lowerDet:0};
 function test(Q,cols,maxk){for(let k=1;k<=maxk;k++)for(const J of subsets(Q,k)){
  const sets=subsets(Q,k),dets=sets.map(I=>det(I.map(i=>J.map(j=>cols(i,j))))),mass=dets.reduce((a,d)=>a+norm(d),0n),target=BigInt(Q)**BigInt(k);
  ok(mass===target,"CB mass");stats.mass++;
  let fact=1n;for(let i=1;i<=k;i++)fact*=BigInt(i);
  ok(fact*BigInt(sets.length)<=target,"factorial");stats.lowerDet++;
  for(let h=0;h<Q;h++)for(let b=0;b<k;b++){
   let m=zero,e=0n,excluded=0n;
   for(let l=0;l<sets.length;l++){
    let d=dets[l],c=det(sets[l].map(i=>J.map((j,jj)=>cols(i,jj===b?h:j))));
    m=add(m,mul(conj(d),c));if(norm(d)>0n)e+=norm(c);else excluded+=norm(c);
   }
   let same=J[b]===h,other=J.includes(h)&&!same;
   ok(eq(m,same?[target,0n]:zero),"mean");stats.mixed++;
   ok(e+excluded===(other?0n:target)&&e<=target,"second moment");stats.energy++;
   if(!other&&dets.every(d=>norm(d)>0n)){ok(e===target,"sharp");stats.sharp++}
  }
 }}
 const roots=[[1n,0n],[0n,1n],[-1n,0n],[0n,-1n]];
 for(let q of [1,2,4])test(q,(i,j)=>roots[(i*j*(4/q))%4],q);
 for(let q of [4,8])test(q,(i,j)=>{let x=i&j,p=0;while(x){p^=x&1;x>>=1}return [p?-1n:1n,0n]},Math.min(q,4));
 return stats;
}
console.log("PASS", JSON.stringify(checks()));
