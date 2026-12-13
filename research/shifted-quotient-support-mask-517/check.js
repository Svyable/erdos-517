'use strict';
function replay(){
  let seed=715517n;
  function rnd(n){seed=(1664525n*seed+1013904223n)%4294967296n;return Number(seed%BigInt(n));}
  const zero=n=>Array(n).fill(0n);
  const abs=x=>x<0n?-x:x;
  const check=(x,m)=>{if(!x)throw Error(m)};
  const mul=(a,b)=>{const c=zero(a.length+b.length-1);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c};
  function remainders(c,limit){
    let d=c.length, r=[1n,...zero(d-1)], out=[r];
    for(let n=1;n<=limit;n++){let t=r[d-1],s=zero(d);for(let i=0;i<d;i++)s[i]=(i?r[i-1]:0n)-t*c[i];out.push(s);r=s;}
    return out;
  }
  function invReverse(c,limit){
    const d=c.length,b=[1n],reach=[true];
    for(let l=1;l<=limit;l++){let v=0n,h=false;for(let i=0;i<d;i++)if(c[i]!==0n&&d-i<=l){v-=c[i]*b[l-(d-i)];h=h||reach[l-(d-i)];}b.push(v);reach.push(h);}
    return {b,reach};
  }
  let fixtures=0,formula=0,semigroup=0,mask=0,tail=0,contraction=0,sharp=0,sharpRows=0,confluent=0;
  function test(c,L,repeated=false,exact=false){
    const d=c.length,M=d+L,limit=M+8,rr=remainders(c,limit),{b,reach}=invReverse(c,limit-d);
    fixtures++;if(repeated)confluent++;
    for(let k=0;k<=limit-d;k++)for(let s=0;s<d;s++){
      let v=0n,possible=false;
      for(let i=0;i<=s;i++)if(c[i]!==0n&&s<=k+i){v-=c[i]*b[k+i-s];possible=possible||reach[k+i-s];}
      check(v===rr[d+k][s],"division formula");formula++;
      check(possible||v===0n,"semigroup mask");semigroup++;
    }
    const support=c.map((x,i)=>x!==0n?i:-1).filter(i=>i>=0);
    const early=Array.from({length:d},(_,i)=>i).filter(()=>rnd(4)===0);
    const late=Array.from({length:L+1},(_,k)=>k).filter(()=>rnd(3)===0);
    const U=new Set(early);
    for(const k of late)for(const i of support)for(let h=0;h<=k&&i+h<d;h++)U.add(i+h);
    check(U.size<=early.length+support.length*(L+1),"mask count");mask++;
    const rows=Array.from({length:d},(_,i)=>i).filter(s=>!U.has(s));
    const repair=early.concat(late.map(k=>d+k));
    const weights=Array.from({length:limit+1},()=>BigInt(rnd(7)-3));
    const actual=new Set(repair.concat(Array.from({length:8},(_,i)=>M+1+i).filter(()=>rnd(2))));
    for(const s of rows){
      for(const u of repair){check(rr[u][s]===0n,"forbidden row");mask++;}
      let v=0n,t=0n;
      for(const u of actual){v+=weights[u]*rr[u][s];if(u>M)t+=weights[u]*rr[u][s];}
      check(v===t,"exact tail restriction");tail++;
    }
    const R=2n*c.reduce((v,x)=>v+abs(x),0n)+2n;
    const A=c.reduce((v,x,i)=>v+abs(x)*R**BigInt(i),0n);
    check(2n*A<=R**BigInt(d),"radius");contraction++;
    for(let u=d;u<=limit;u++){
      const num=rr[u].reduce((v,x,s)=>v+abs(x)*R**BigInt(s),0n);
      check(num*R**BigInt(d)<=A*R**BigInt(u),"contracting remainder");contraction++;
    }
    if(exact){
      const all=new Set();
      for(let k=0;k<=L;k++)for(let s=0;s<d;s++)if(rr[d+k][s]!==0n)all.add(s);
      check(all.size===support.length*(L+1),"sharp coordinate cover");sharp++;sharpRows+=all.size;
    }
  }
  for(let j=0;j<220;j++){
    const d=2+rnd(30),L=rnd(Math.min(d,7)),c=zero(d);c[0]=BigInt(1+rnd(5));
    for(let i=1;i<d;i++)if(rnd(5)===0)c[i]=BigInt(rnd(9)-4);
    test(c,L);
  }
  for(let j=1;j<=6;j++)for(let m=1;m<=5;m++){
    let t=[1n],a=zero(m+1);a[0]=-1n;a[m]=1n;
    for(let k=0;k<j;k++)t=mul(t,a);test(t.slice(0,-1),Math.min(5,t.length-2),true);
  }
  for(let j=1;j<=6;j++)for(let k=1;k<=4;k++){
    let t=[1n];for(let i=0;i<j;i++)t=mul(t,[-2n,1n]);for(let i=0;i<k;i++)t=mul(t,[3n,1n]);
    test(t.slice(0,-1),3,true);
  }
  for(let K=1;K<=5;K++)for(let L=0;L<=6;L++){
    const c=zero((K+1)*(L+1));for(let i=0;i<K;i++)c[i*(L+1)]=BigInt(i+1);test(c,L,false,true);
  }
  return {fixtures,formula,semigroup,mask,tail,contraction,sharp,sharpRows,confluent};
}
console.log(JSON.stringify(replay()));
