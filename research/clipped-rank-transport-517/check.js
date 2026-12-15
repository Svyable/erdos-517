"use strict";
// Exact BigInt rational checks. Analytic theorem is not certified by these tests.
function runChecks(){
  const req=(x,m)=>{if(!x)throw Error(m)};
  const abs=x=>x<0n?-x:x;
  const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){let t=a%b;a=b;b=t}return a};
  const R=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);req(d!==0n,"zero denominator");if(d<0n){n=-n;d=-d}const g=gcd(n,d);return [n/g,d/g]};
  const add=(a,b)=>R(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
  const neg=a=>[-a[0],a[1]];
  const sub=(a,b)=>add(a,neg(b));
  const mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]);
  const div=(a,b)=>R(a[0]*b[1],a[1]*b[0]);
  const cmp=(a,b)=>{let x=a[0]*b[1]-b[0]*a[1];return x<0n?-1:x>0n?1:0};
  const min=(a,b)=>cmp(a,b)<=0?a:b;
  const eq=(a,b)=>cmp(a,b)===0;
  const sum=a=>a.reduce(add,R(0));
  const sq=a=>mul(a,a);
  const choose=(n,k)=>{let c=1n;for(let i=1;i<=k;i++)c=c*BigInt(n-i+1)/BigInt(i);return c};
  function capacity(s,k){
    const memo=new Map();
    function C(l,u){
      if(l===k||u===k)return R(1);
      const key=l+":"+u;
      if(memo.has(key))return memo.get(key);
      const a=s[k]-s[l],b=s[u]-s[k];
      const c=min(mul(R(a+b,a),C(l+1,u)),mul(R(a+b,b),C(l,u-1)));
      memo.set(key,c);return c;
    }
    return C(0,s.length-1);
  }
  function pathCosts(s,k){
    const costs=[];
    function walk(l,u,p){
      if(l===u){costs.push(p);return}
      const w=s[u]-s[l];
      if(l<k)walk(l+1,u,mul(p,R(w,s[k]-s[l])));
      if(k<u)walk(l,u-1,mul(p,R(w,s[u]-s[k])));
    }
    walk(0,s.length-1,R(1));return costs.reduce(min);
  }
  let masks=0,tags=0,paths=0,rankSharp=0,geometry=0,variance=0,sharpVariance=0,jet=0;
  for(let mask=0;mask<(1<<10);mask++){
    const s=[0];for(let j=1;j<=10;j++)if(mask&(1<<(j-1)))s.push(j);
    masks++;
    const K=s.length-1;
    for(let k=0;k<=K;k++){
      let c=capacity(s,k);tags++;
      req(cmp(c,R(1))>=0&&cmp(c,R(choose(K,k)))<=0,"rank bound");
      req(eq(c,capacity(s.map(x=>s[K]-x).reverse(),K-k)),"reflection");
      req(eq(c,capacity(s.map(x=>3*x+7),k)),"affine invariance");
      req(eq(c,pathCosts(s,k)),"all paths");paths++;
      let top=R(1);for(let j=k+1;j<=K;j++)top=mul(top,R(s[j]-s[0],s[j]-s[k]));
      req(cmp(c,top)<=0,"one-sided cost");
    }
  }
  for(let K=0;K<=14;K++)for(let d=1;d<=6;d++)for(let k=0;k<=K;k++){
    const s=Array.from({length:K+1},(_,i)=>d*i);
    req(eq(capacity(s,k),R(choose(K,k))),"AP equality");rankSharp++;
  }
  for(let n=3;n<=100;n++){req(eq(capacity([0,1,n],1),R(n,n-1)),"three-term geometry");geometry++}
  for(let a=-2;a<=2;a++)for(let b=-2;b<=2;b++)for(let c=-2;c<=2;c++)for(let d=-2;d<=2;d++){
    let xs=[a,b,c,d].map(R0=>R(R0)),mu=div(sum(xs),R(4));xs=xs.map(x=>sub(x,mu));
    const v=div(sum(xs.map(sq)),R(4));
    for(let l=0;l<=8;l++){let L=R(l,2),H=div(sum(xs.map(x=>{let t=neg(add(x,L));return cmp(t,R(0))>0?t:R(0)})),R(4));req(cmp(mul(R(4),mul(H,add(L,H))),v)<=0,"variance clip");variance++}
  }
  for(let s=1;s<=25;s++)for(let l=0;l<s;l++){
    let S=R(s),L=R(l),p=R(s+l,2*s),q=sub(R(1),p),x=sub(S,L),y=neg(add(S,L));
    req(eq(add(mul(p,x),mul(q,y)),R(0)),"mean");
    let v=add(mul(p,sq(x)),mul(q,sq(y))),H=mul(q,S);
    req(eq(v,sub(sq(S),sq(L)))&&eq(v,mul(R(4),mul(H,add(L,H)))),"two-level equality");sharpVariance++;
  }
  for(let n=2;n<=10;n++)for(let M=n;M<=n+8;M++){
    const a=Array.from({length:M+2},(_,j)=>R(j===0||j===1||j===n?1:0));
    const g=[R(0)];
    for(let j=1;j<=M;j++){
      let x=mul(R(j),a[j]);for(let k=1;k<j;k++)x=sub(x,mul(mul(R(k),g[k]),a[j-k]));
      g[j]=div(x,R(j));
    }
    for(const bump of [-100,0,100]){
      g[M+1]=R(bump);
      const e=[R(1)];for(let j=1;j<=M+1;j++){
        let x=R(0);for(let k=1;k<=j;k++)x=add(x,mul(mul(R(k),g[k]),e[j-k]));
        e[j]=div(x,R(j));if(j<=M)req(eq(e[j],a[j]),"locked sparse jet");
      }jet++;
    }
  }
  return {masks,tags,paths,rankSharp,geometry,variance,sharpVariance,jet};
}
console.log(JSON.stringify(runChecks()));
