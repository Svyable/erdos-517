"use strict";
// Exact BigInt regression tests; finite arithmetic only, not an analytic certificate.
console.log("WEIGHTED_RECTANGLE_REPLAY_PASS", JSON.stringify((function replay() {
  const zero=[0n,0n], add=(a,b)=>[a[0]+b[0],a[1]+b[1]], sub=(a,b)=>[a[0]-b[0],a[1]-b[1]], mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]], scale=(a,k)=>[a[0]*k,a[1]*k], conj=a=>[a[0],-a[1]], sq=a=>a[0]**2n+a[1]**2n;
  let seed=91827n, checks=0, fixtures=0;
  function rng(m){seed=(1664525n*seed+1013904223n)%4294967296n;return Number(seed%BigInt(m));}
  function ok(x){if(!x)throw Error("exact check "+checks);checks++;}
  function test(a, D, w, h) {
    fixtures++;
    const N=a.length-1, p=a.map(sq), A=i=>a[i]??zero, P=i=>p[i]??0n, W=D.reduce((t,d)=>t+w[d],0n), M=p.reduce((t,x)=>t+x,0n);
    const R=(i,d)=>sub(scale(A(i+d),BigInt(i+d)),mul(h[d],A(i)));
    let E=0n, L=0n, Top=0n, Bottom=0n, wedge=0n, topDirect=0n;
    let Y=0n;for(let i=0;i<=N;i++)Y+=BigInt(i)**2n*P(i);
    let maxW=0n,maxP=0n;for(const d of D)if(w[d]>maxW)maxW=w[d];for(const x of p)if(x>maxP)maxP=x;
    const kappa=maxW*M<maxP*W?maxW*M:maxP*W;
    for(let i=0;i<=N;i++){
      let m=0n,c=0n,e=0n,z=zero;
      for(const d of D){m+=w[d]*P(i+d);c+=w[d]*P(i-d);e+=w[d]*sq(R(i,d));z=add(z,scale(mul(conj(A(i+d)),R(i,d)),w[d]));}
      ok(m<=kappa&&c<=kappa);E+=e;Top+=c*e;Bottom+=m*e;let local=0n;
      for(let j=0;j<D.length;j++)for(let k=j+1;k<D.length;k++){
        const u=D[j],v=D[k],weight=w[u]*w[v], b=A(i+u), cc=A(i+v), ru=R(i,u),rv=R(i,v),tv=R(i+u,v),tu=R(i+v,u);
        const left=scale(mul(b,cc),BigInt(u-v)), top=mul(A(i),sub(tv,tu)), bot=sub(mul(cc,ru),mul(b,rv));
        ok(sq(sub(left,add(top,bot)))===0n);L+=weight*sq(left);local+=weight*sq(bot);topDirect+=weight*sq(top);
      }
      ok(local===m*e-sq(z));wedge+=local;
    }
    ok(topDirect<=2n*Top);ok(wedge<=Bottom);ok(Top<=kappa*E&&Bottom<=kappa*E);
    const excess=L-2n*Top-Bottom;ok(excess<=0n||excess**2n<=8n*Top*Bottom);ok(L<=6n*kappa*E);
    let weightedK=0n;
    for(const d of D){
      let T=0n,K=zero,Ed=0n;
      for(let i=0;i<=N;i++){let y=scale(A(i+d),BigInt(i+d));T+=sq(y);K=add(K,mul(conj(A(i)),y));Ed+=sq(R(i,d));}
      ok(M*Ed===M*T-sq(K)+sq(sub(scale(h[d],M),K)));
      weightedK+=w[d]*sq(K);
    }
    const k=a.filter(x=>sq(x)>0n).length;
    ok(weightedK<=maxW*BigInt(k)*M*Y);
    const B=Math.floor(N/2);
    let tail=0n, count=0n, prefix=0n;
    for(let i=0;i<=N;i++)if(i>B)tail+=P(i);else{prefix+=P(i);if(P(i)>0n)count++;}
    const x=maxW*BigInt(count)*prefix*Y, y=W*tail*Y, q=weightedK-x-y;
    ok(q<=0n||q*q<=4n*x*y);
    return L;
  }
  for(let f=0;f<180;f++){
    const N=4+rng(16), a=Array.from({length:N+1},()=>rng(3)===0?zero:[BigInt(rng(9)-4),BigInt(rng(9)-4)]);
    a[0]=[1n,0n]; const D=Array.from({length:1+rng(6)},(_,i)=>i+1),w={},h={};
    for(const d of D){w[d]=BigInt(rng(6));h[d]=[BigInt(rng(7)-3),BigInt(rng(7)-3)];}
    test(a,D,w,h);
  }
  for(let d=3;d<=24;d++){
    const N=5*d, a=Array.from({length:N+1},()=>zero);
    let fact=1n;for(let k=0;k<=5;k++){if(k)fact*=BigInt(k);a[k*d]=[120n/fact,0n];}
    const D=Array.from({length:d-1},(_,i)=>i+1),w={},h={};for(const v of D){w[v]=1n;h[v]=zero;}
    ok(test(a,D,w,h)===0n);
  }
  return {fixtures,checks};
})()));
