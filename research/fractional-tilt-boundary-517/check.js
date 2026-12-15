'use strict';
function replay() {
  const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
  const R=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b===0n)throw Error("zero denominator");if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return [a/g,b/g];};
  const add=(a,b)=>R(a[0]*b[1]+b[0]*a[1],a[1]*b[1]), neg=a=>R(-a[0],a[1]), sub=(a,b)=>add(a,neg(b)), mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]), div=(a,b)=>R(a[0]*b[1],a[1]*b[0]), pow=(a,n)=>R(a[0]**BigInt(n),a[1]**BigInt(n)), le=(a,b)=>a[0]*b[1]<=b[0]*a[1], eq=(a,b)=>le(a,b)&&le(b,a);
  const sum=a=>a.reduce(add,R(0)), sq=a=>pow(a,2), avg=(a,w)=>sum(a.map((x,i)=>mul(x,w[i]))), varOf=(a,w)=>sub(avg(a.map(sq),w),sq(avg(a,w)));
  const cov=(a,b,w)=>sub(avg(a.map((x,i)=>mul(x,b[i])),w),mul(avg(a,w),avg(b,w)));
  const assert=(x,msg)=>{if(!x)throw Error(msg);};
  const counts={variance:0,lipschitz:0,interpolation:0,covariance:0,reciprocal:0,secant:0,boundary:0};
  for(let seed=1;seed<=300;seed++){
    const k=2+seed%6, ns=[...Array(k)].map((_,i)=>i*(1+seed%3)+(seed+i*i)%3).sort((a,b)=>a-b);
    const ws=[...Array(k)].map((_,i)=>R(1+(seed*3+i*i+7*i)%13)), W=sum(ws), w=ws.map(x=>div(x,W));
    const n=ns.map(x=>R(x)), Vn=varOf(n,w);
    for(const q of [R(0),R(1,4),R(2,3),R(9,10),R(1)]){
      const x=ns.map(j=>pow(q,j)), Vx=varOf(x,w);
      let pair=R(0);
      for(let i=0;i<k;i++)for(let j=0;j<k;j++){
        const dx=sq(sub(x[i],x[j])), dn=sq(sub(n[i],n[j]));
        assert(le(dx,mul(sq(sub(R(1),q)),dn)),"discrete Lipschitz");counts.lipschitz++;
        pair=add(pair,mul(mul(w[i],w[j]),dx));
      }
      assert(eq(Vx,div(pair,R(2))),"pairwise variance");counts.variance++;
      assert(le(Vx,mul(sq(sub(R(1),q)),Vn)),"variance Lipschitz");counts.variance++;
    }
    const a=[...Array(k)].map((_,i)=>R((seed+5*i*i)%17-8,1+i%3));
    const b=[...Array(k)].map((_,i)=>R((seed*7+3*i*i)%19-9,1+(i+seed)%4));
    const C=cov(a,b,w);
    assert(le(sq(C),mul(varOf(a,w),varOf(b,w))),"covariance CS");counts.covariance++;
    const z=avg(a,w), B=avg(b,w), derivative=sub(avg(a.map((v,i)=>mul(R(2),mul(v,b[i]))),w),mul(R(2),mul(z,B)));
    assert(eq(derivative,mul(R(2),C)),"tilt derivative algebra");counts.covariance++;
    const relative=w.map(v=>mul(R(k),v)), inv=relative.map(v=>div(R(1),v)), uniform=R(1,k);
    assert(eq(avg(inv,w),R(1)),"inverse expectation");counts.reciprocal++;
    const inverseProduct=mul(uniform,sum(inv)), inverseVar=varOf(inv,w);
    assert(eq(inverseVar,sub(inverseProduct,R(1))),"inverse variance");counts.reciprocal++;
    const mismatch=sub(mul(uniform,sum(a)),avg(a,w));
    assert(eq(cov(a,inv,w),mismatch),"inverse covariance");counts.reciprocal++;
    assert(le(sq(mismatch),mul(varOf(a,w),inverseVar)),"inverse pressure");counts.reciprocal++;
    const roots=[...Array(k)].map((_,i)=>R(1+(seed*5+i*i)%8,1+(seed+i)%4));
    for(let den=2;den<=6;den++){
      const y=roots.map(x=>pow(x,den)), E=avg(y,w), M=y.reduce((u,v)=>le(u,v)?v:u);
      for(let num=1;num<den;num++){
        const Z=avg(roots.map(x=>pow(x,num)),w);
        assert(le(pow(Z,den),pow(E,num)),"fractional Jensen");counts.interpolation++;
        assert(le(pow(E,den),mul(pow(Z,den),pow(M,den-num))),"fractional cap");counts.interpolation++;
      }
    }
  }
  for(let seed=1;seed<=1500;seed++){
    const T=R(1+seed%11,1+seed%5), C=R(1+seed%9,1+seed%3), center=R(seed%13-6), slope=R(seed%17-8), curvature=R(seed%7,2);
    const left=add(sub(center,mul(slope,T)),mul(curvature,sq(T))), right=add(add(center,mul(slope,T)),mul(curvature,sq(T)));
    const muMinus=sub(slope,mul(R(2),mul(curvature,T))), muPlus=add(slope,mul(R(2),mul(curvature,T)));
    const perturb=div(C,mul(R(4),T));
    const lp=add(slope,seed%2?perturb:neg(perturb)), pCenter=sub(center,C), pLeft=add(sub(pCenter,mul(lp,T)),mul(curvature,sq(T))), pRight=add(add(pCenter,mul(lp,T)),mul(curvature,sq(T)));
    assert(le(pLeft,left)&&le(pRight,right),"admissible endpoint");counts.secant++;
    assert(le(sub(mul(muMinus,T),C),mul(lp,T))&&le(mul(lp,T),add(mul(muPlus,T),C)),"secant charge");counts.secant++;
    const A=R(seed%19,1+seed%5), B=R(seed%23,1+seed%7), H=add(mul(R(2),B),R(seed%5,3));
    const gap2=mul(mul(R(4),mul(A,B)),R(seed%11,10));
    assert(le(gap2,mul(R(2),mul(H,A))),"boundary pressure");counts.boundary++;
  }
  return counts;
}
console.log(JSON.stringify(replay()));
