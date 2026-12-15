'use strict';
function replay(){
  const assert=(b,msg)=>{if(!b)throw Error(msg)};
  const fact=[1n];for(let i=1;i<=50;i++)fact.push(fact[i-1]*BigInt(i));
  const subsets=(n)=>Array.from({length:1<<n},(_,m)=>Array.from({length:n},(_,i)=>i).filter(i=>(m>>i)&1));
  function det(a){
    const n=a.length;if(!n)return 1n;
    let b=a.map(row=>row.slice()),old=1n,sign=1n;
    for(let i=0;i<n-1;i++){
      if(b[i][i]===0n){
        let j=i+1;while(j<n&&b[j][i]===0n)j++;
        if(j===n)return 0n;
        [b[i],b[j]]=[b[j],b[i]];sign=-sign;
      }
      let p=b[i][i];
      for(let j=i+1;j<n;j++)for(let k=i+1;k<n;k++){
        let v=b[j][k]*p-b[j][i]*b[i][k];
        assert(v%old===0n,"Bareiss exact division");b[j][k]=v/old;
      }
      for(let j=i+1;j<n;j++)b[j][i]=0n;
      old=p;
    }
    return sign*b[n-1][n-1];
  }
  function inverse(a,N){
    let v=[1n];for(let n=1;n<=N;n++){
      let s=0n;for(let j=1;j<=n;j++)s+=a[j]*v[n-j];v.push(-s);
    }return v;
  }
  function logMomentCoefficients(a,N){
    let b=[0n],Z=[1n];
    for(let n=1;n<=N;n++){
      let v=BigInt(n)*a[n];for(let j=1;j<n;j++)v-=b[j]*a[n-j];b.push(v);
      let s=0n;for(let j=1;j<=n;j++)s+=b[j]*b[j]*Z[n-j]*(fact[n-1]/fact[n-j]);Z.push(s);
    }return {b,Z};
  }
  function graph(a,v,J,K){
    let R=[],G=[];
    for(let k=0;k<K;k++){
      R.push([]);G.push([]);
      for(let s=1;s<=J;s++){
        let x=0n,y=0n,p=false,q=false;
        for(let j=0;j<s;j++){let t=a[k+s-j]*v[j];x+=t;p=p||t!==0n;}
        for(let j=s;j<=k+s;j++){let t=a[k+s-j]*v[j];y+=t;q=q||t!==0n;}
        assert(x===-y,"dual convolution");
        assert(x===0n||(p&&q),"allowed edge");
        R[k].push(x);G[k].push(p&&q);
      }
    }return {R,G};
  }
  function weights(G,J,K){
    const out=new Set();
    function walk(k,used,d){
      if(k===K){out.add(d);return;}
      walk(k+1,used,d);
      for(let j=0;j<J;j++)if(G[k][j]&&!(used&(1<<j)))walk(k+1,used|(1<<j),d+k+j+1);
    }
    walk(0,0,0);return out;
  }
  function minorCoeffs(R,J,K,limit,allowed,counts){
    const C=Array(limit+1).fill(0n);
    const rs=subsets(K),cs=subsets(J);
    for(const I of rs)for(const S of cs){
      if(I.length!==S.length)continue;
      let d=I.reduce((a,b)=>a+b,0)+S.reduce((a,b)=>a+b+1,0);
      if(d>limit)continue;
      let u=det(I.map(i=>S.map(s=>R[i][s])));
      C[d]+=u*u;
      if(u!==0n){assert(allowed.has(d),"matching degree");counts.nonzeroMinor++;}
      counts.minor++;
    }
    return C;
  }
  const counts={fixtures:0,reciprocal:0,edges:0,matching:0,minor:0,nonzeroMinor:0,coefficientBound:0,fullCoefficient:0,gapBound:0,periodicWall:0,poissonRecurrence:0};
  // Arbitrary signed sparse integer jets, not analytic global assertions.
  for(let seed=1;seed<=80;seed++){
    const J=1+(seed%5),K=1+((seed*3+1)%5),N=Math.max(J*K,J+K-1,13);
    const a=Array(N+1).fill(0n);a[0]=1n;
    const L=seed%4,blank=seed%3===0;
    for(let n=1;n<=N;n++){
      let x=(seed*13+n*17+n*n*seed)%7-3;
      if((n+seed)%3===0||(blank&&n>L))x=0;
      a[n]=BigInt(x);
    }
    const v=inverse(a,N),{Z}=logMomentCoefficients(a,N);
    for(let n=1;n<=N;n++){
      let z=0n;for(let j=0;j<=n;j++)z+=a[j]*v[n-j];
      assert(z===0n,"reciprocal");counts.reciprocal++;
    }
    const {R,G}=graph(a,v,J,K),D=weights(G,J,K);
    counts.edges+=J*K;
    for(let d of D){assert(d<=J*K,"rectangle capacity");counts.matching++;}
    const C=minorCoeffs(R,J,K,J*K,D,counts);
    for(let d=0;d<=J*K;d++){
      assert(C[d]*fact[d]<=Z[d],"coefficient majorant");
      counts.coefficientBound++;
    }
    if(blank){
      let ell=Math.min(L,J,K),upper=ell*(J+Math.min(L,K)-ell);
      assert(Math.max(...D)<=upper,"gap rank bound");counts.gapBound++;
    }
    // Full degree <=7 is exactly captured by a 7 by 7 rectangle.
    const full=graph(a,v,7,7),fd=weights(full.G,7,7);
    const fc=minorCoeffs(full.R,7,7,7,fd,counts);
    for(let d=0;d<=7;d++){
      assert(fc[d]*fact[d]===Z[d],"exact full coefficient");
      counts.fullCoefficient++;
    }
    counts.fixtures++;
  }
  for(let p=12;p<=120;p+=12){
    let J=p/3,K=J,NN=J+K-1;
    const a=Array(NN+1).fill(0n);a[0]=1n;
    const v=inverse(a,NN),{R,G}=graph(a,v,J,K);
    for(let k=0;k<K;k++)for(let j=0;j<J;j++){
      assert(!G[k][j]&&R[k][j]===0n,"period gap");counts.periodicWall++;
    }
    assert(9*p*p<16*p*p,"unmasked threshold");counts.periodicWall++;
  }
  // Positive exponential recurrence for isolated frequency p with A=1/4.
  for(let p of [4,8]){
    let N=5*p,Z=[1n],b=Array(N+1).fill(0n);b[p]=BigInt(p/4);
    for(let n=1;n<=N;n++){
      let val=0n;for(let j=1;j<=n;j++)val+=b[j]*b[j]*Z[n-j]*(fact[n-1]/fact[n-j]);
      Z.push(val);
      if(n%p)assert(val===0n,"Poisson degree holes");
      else {let m=n/p;assert(val*16n**BigInt(m)*fact[m]===fact[n]*BigInt(p)**BigInt(m),"Poisson masses");}
      counts.poissonRecurrence++;
    }
  }
  return counts;
}
console.log(JSON.stringify(replay()));
