'use strict';
// Exact finite algebra only; not analytic or Lean certification.
function check(){
  const assert=(p,msg)=>{if(!p)throw Error(msg);};
  const pow=(x,n)=>x**BigInt(n);
  const ge2=(n,d,e)=>e>=0?n>=d*(1n<<BigInt(e)):n*(1n<<BigInt(-e))>=d;
  let scalar=0, stop=0, pair=0, det=0, sharp=0;
  const laws=[];
  for(let a=-3;a<=3;a++)for(let b=-3;b<=3;b++)for(let c=-3;c<=3;c++){
    const k=[a,b,c],w=[1,1,2];
    let n=0n,m=0,p=0;
    for(let i=0;i<3;i++){n+=BigInt(w[i])*(1n<<BigInt(k[i]+3));m+=w[i]*k[i];p+=w[i]*Math.max(k[i],0);}
    assert(ge2(pow(n,4),pow(32n,4),m),"scalar Jensen");scalar++;
    for(let t=-3;t<=3;t++){
      let h=k.reduce((s,x,i)=>s+w[i]*Math.max(x-t,0),0);
      const den=t>=0?32n*(1n<<BigInt(t)):32n;
      const num=t>=0?n:n*(1n<<BigInt(-t));
      assert(ge2(pow(den+num,4),pow(den,4),h),"stop loss");stop++;
    }
    laws.push({n,m,p,neg:Math.max(-m,0)});
  }
  for(const a of laws)for(const b of laws){
    let n=a.n*b.n,d=1024n;
    assert(ge2(pow(n,4),pow(d,4),-a.neg-b.neg),"negative coherence vs determinant");det++;
    if(n>d)continue;
    assert(ge2(pow(n,4),pow(d,4),a.p+b.p-a.neg-b.neg-8),"full-log floor");pair++;
    if(n===d)sharp++;
  }
  const frames=[
    {d:1n,M:[[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]]},
    {d:2n,M:[[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]]},
    {d:5n,M:[[3,-4,0,0],[4,3,0,0],[0,0,3,-4],[0,0,4,3]]}
  ];
  let collision=0,reverse=0,tail=0,zero=0;
  for(const fr of frames){
    const d=fr.d,M=fr.M.map(r=>r.map(BigInt));
    for(let j=1;j<=4;j++){
      for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++){
        let mean=BigInt(a+2*b+c),T=BigInt(Math.max(a,b,c));
        let offsets=[mean,BigInt(a-c),BigInt(a-2*b+c),BigInt(a-c)];
        let Y=Array.from({length:4},(_,u)=>Array.from({length:4},(_,v)=>offsets[(u-v+4)%4]));
        for(let mask=0;mask<16;mask++){
          let kept=i=>Boolean(mask&(1<<i));
          let total=d*d*BigInt(j),del=0n,L=0n,e=0n,r=0n,s=0n;
          for(let u=0;u<4;u++){
            if(!kept(u))for(let v=0;v<j;v++)del+=M[u][v]**2n;
            for(let v=0;v<4;v++){
              if(kept(u)&&kept(v)&&u!==v)L+=Y[u][v]**2n;
              for(let z=0;z<j;z++){
                let x=M[u][z]*Y[u][v]*M[v][z];e+=x;
                if(kept(u)&&kept(v))r+=x;
                if(!kept(u)&&!kept(v))s+=x;
              }
            }
          }
          assert(e>=0n&&r>=0n&&s>=0n,"positive forms");
          assert((r-mean*(total-del))**2n<=L*(total-del)*d*d,"collision trace");collision++;
          assert(s<=4n*T*del,"tail");tail++;
          if(r>e+s)assert((r-e-s)**2n<=4n*e*s,"reverse triangle");reverse++;
          if(del===0n)zero++;
        }
      }
    }
  }
  return {scalar,stop,det,pair,detEqual:sharp,collision,tail,reverse,zeroTail:zero};
}
console.log(JSON.stringify(check()));
