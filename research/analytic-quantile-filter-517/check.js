'use strict';
function replay(){
 const assert=(b,msg)=>{if(!b)throw Error(msg)};
 const abs=x=>x<0n?-x:x;
 function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a}
 function Q(a,b=1n){a=BigInt(a);b=BigInt(b);assert(b!==0n,"denominator");if(b<0n){a=-a;b=-b}const g=gcd(a,b);return[a/g,b/g]}
 const zero=Q(0),one=Q(1),add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>Q(a[0]*b[1]-b[0]*a[1],a[1]*b[1]),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),pow=(a,n)=>Q(a[0]**BigInt(n),a[1]**BigInt(n)),eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],le=(a,b)=>a[0]*b[1]<=b[0]*a[1];
 const count={cyclotomicDivisions:0,characterFilters:0,reflection:0,geometricSums:0,geometricMajorants:0,quantileFixtures:0,quantileMonotonicity:0,quantileMomentChecks:0,quantileResidualChecks:0,quantileEnergyChecks:0,smallMomentBounds:0};
 function trim(a){while(a.length>1&&a[a.length-1]===0n)a.pop();return a}
 function polyDiv(a,b){a=trim(a.slice());b=trim(b.slice());assert(b[b.length-1]===1n,"monic divisor");let c=Array(Math.max(1,a.length-b.length+1)).fill(0n);
  while(a.length>=b.length&&!(a.length===1&&a[0]===0n)){let k=a.length-b.length,d=a[a.length-1];c[k]=d;for(let i=0;i<b.length;i++)a[i+k]-=d*b[i];trim(a);}
  return [trim(c),a]
 }
 let cyclo=[null];
 for(let q=1;q<=32;q++){
  let a=Array(q+1).fill(0n);a[0]=-1n;a[q]=1n;
  for(let d=1;d<q;d++)if(q%d===0){let [z,r]=polyDiv(a,cyclo[d]);assert(r.every(v=>v===0n),"cyclotomic division");a=z;count.cyclotomicDivisions++;}
  cyclo.push(a);
  for(let k=-2*q;k<=2*q;k++){
   let sum=Array(q).fill(0n);for(let l=0;l<q;l++)sum[((k*l)%q+q)%q]++;
   sum[0]-=k%q===0?BigInt(q):0n;
   assert(polyDiv(sum,cyclo[q])[1].every(v=>v===0n),"character orthogonality");count.characterFilters++;
  }
 }
 const cadd=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])], cmul=(a,b)=>[sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0]))],conj=a=>[a[0],sub(zero,a[1])],cs=(a,t)=>[mul(a[0],t),mul(a[1],t)];
 const roots=[[one,zero],[zero,one],[Q(-1),zero],[zero,Q(-1)]];
 for(let seed=1;seed<=30;seed++)for(let angle=0;angle<4;angle++)for(let yy=1;yy<=4;yy++){
  let c=[zero,zero],rhs=zero,y=Q(yy+4,4);
  for(let n=1;n<=5;n++){
   const h=[Q((seed+n*3)%11-5,17),Q((seed*n)%9-4,19)],rot=roots[(n*angle)%4];
   const first=cs(cmul(h,rot),div(one,pow(y,n))),second=cs(cmul(conj(h),conj(rot)),pow(y,n));
   c=cadd(c,cadd(first,second));
   rhs=add(rhs,add(first[0],cs(cmul(h,rot),pow(y,n))[0]));
  }
  assert(eq(c[0],rhs),"reflected real density");count.reflection++;
 }
 function S(J,v){const d=sub(one,v);return add(add(div(Q(J*J),d),div(mul(Q(2*J),v),pow(d,2))),div(mul(v,add(one,v)),pow(d,3)))}
 for(let q=2;q<=13;q++)for(let num=1;num<q;num++)for(let J=1;J<=8;J++){
  const u=Q(num,q),v=pow(u,2),t=pow(u,3);
  let s=zero;
  for(let N=1;N<=12;N++){
   s=add(s,mul(Q((J+N-1)**2),pow(v,N-1)));
   assert(eq(s,sub(S(J,v),mul(pow(v,N),S(J+N,v)))),"geometric square sum");count.geometricSums++;
   const w=mul(t,pow(u,N));
   assert(le(div(mul(Q(J+N),w),sub(one,w)),div(mul(Q(J+N),w),sub(one,t))),"geometric majorant");count.geometricMajorants++;
  }
 }
 const TAU=2*Math.PI;
 for(const modes of [[[1,.2,0]],[[5,.25,0]],[[12,.04,.03]],[[1,.2,-.05],[3,-.08,.03]],[[2,.15,.12],[7,-.03,.04]],[[1,3,0]],[[4,2,0]]]){
  for(const [a,b] of [[.08,.12],[.2,.15],[.4,.1]]){
   const Rout=Math.exp(2*a+b),R0=Math.exp(a+b),x=1/R0;
   const K=2*modes.reduce((s,[n,hr,hi])=>s+n*Math.hypot(hr,hi)*Rout**n,0);
   const c=modes.map(([n,hr,hi])=>[n,n*hr*R0**n,n*hi*R0**n]);
   for(const slack of [1,10,40,100]){
    const j=Math.ceil(K)+slack,d=j-K;
    if(j>4000)continue;
    const U=theta=>theta+2/j*c.reduce((s,[n,cr,ci])=>s+(cr*Math.sin(n*theta)+ci*(Math.cos(n*theta)-1))/n,0);
    const rho=theta=>j+2*c.reduce((s,[n,cr,ci])=>s+cr*Math.cos(n*theta)-ci*Math.sin(n*theta),0);
    const angles=[];
    let prev=-1;
    for(let l=0;l<j;l++){
     let target=TAU*l/j,lo=0,hi=TAU;
     for(let it=0;it<60;it++){let mid=(lo+hi)/2;if(U(mid)<target)lo=mid;else hi=mid}
     const theta=(lo+hi)/2;
     assert(theta>prev&&Math.abs(U(theta)-target)<1e-10&&rho(theta)>=d-1e-9,"quantile inverse");
     count.quantileMonotonicity++;prev=theta;angles.push(theta);
    }
    const t=Math.exp(-a*d),B=-Math.log1p(-Math.exp(-b)),L=2*j*B*t/(1-t);
    for(let n=1;n<=24;n++){
     const m=modes.find(v=>v[0]===n),target=m?[n*m[1],n*m[2]]:[0,0];
     const sr=x**n*angles.reduce((s,th)=>s+Math.cos(n*th),0),si=-(x**n)*angles.reduce((s,th)=>s+Math.sin(n*th),0);
     const bound=2*j*Math.exp(-n*b)*t/(1-t);
     assert(Math.hypot(sr-target[0],si-target[1])<=bound+2e-10*Math.max(1,j),"numerical moment bound");
     if(bound<1e-5)count.smallMomentBounds++;
     count.quantileMomentChecks++;
    }
    let norm=0;
    for(let k=0;k<128;k++){
     const theta=TAU*k/128;
     let re=0,im=0;
     for(const [n,hr,hi] of modes){re+=hr*Math.cos(n*theta)-hi*Math.sin(n*theta);im+=hr*Math.sin(n*theta)+hi*Math.cos(n*theta)}
     for(const th of angles){let zr=1-x*Math.cos(theta-th),zi=-x*Math.sin(theta-th);re+=Math.log(Math.hypot(zr,zi));im+=Math.atan2(zi,zr)}
     assert(Math.hypot(re,im)<=L+2e-10*Math.max(1,j),"numerical log residual");
     count.quantileResidualChecks++;
     const mag=Math.exp(re);norm+=((mag*Math.cos(im)-1)**2+(mag*Math.sin(im))**2)/128;
    }
    if(L<300){assert(norm<=Math.expm1(L)**2+1e-12,"sampled residual energy");count.quantileEnergyChecks++;}
    count.quantileFixtures++;
   }
  }
 }
 return count;
}
console.log(JSON.stringify(replay()));
