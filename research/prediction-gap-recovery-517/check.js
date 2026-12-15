'use strict';
// Exact finite checks only; does not certify analytic determinant convergence.
function replay(){
  const assert=(v,msg)=>{if(!v)throw Error(msg)};
  const zero=(a,n)=>n<0||n>=a.length?0n:a[n];
  function det(A){
    const n=A.length;if(!n)return 1n;
    let B=A.map(r=>r.slice()),d=1n,sgn=1n;
    for(let k=0;k<n-1;k++){
      if(B[k][k]===0n){let t=k+1;while(t<n&&B[t][k]===0n)t++;if(t===n)return 0n;[B[t],B[k]]=[B[k],B[t]];sgn=-sgn;}
      const p=B[k][k];
      for(let i=k+1;i<n;i++)for(let j=k+1;j<n;j++){let x=B[i][j]*p-B[i][k]*B[k][j];assert(x%d===0n,"Bareiss division");B[i][j]=x/d;}
      for(let i=k+1;i<n;i++)B[i][k]=0n;d=p;
    }
    return sgn*B[n-1][n-1];
  }
  function gram(a,J){
    return Array.from({length:J},(_,i)=>Array.from({length:J},(_,j)=>{
      let sum=0n;for(let k=0;k<a.length+J-1;k++)sum+=zero(a,k-i)*zero(a,k-j);return sum;
    }));
  }
  function inv(a,J){
    assert(a[0]===1n,"normalized constant");
    let v=[1n];for(let n=1;n<=J;n++){let t=0n;for(let i=1;i<=n;i++)t+=zero(a,i)*v[n-i];v.push(-t);}return v;
  }
  function clusters(a,j){
    const out=[];let curr=null,last=-1;
    for(let n=0;n<a.length;n++)if(a[n]!==0n){if(curr===null||n-last>j){curr={start:n,values:[]};out.push(curr);}while(curr.values.length<n-curr.start)curr.values.push(0n);curr.values.push(a[n]);last=n;}return out;
  }
  const counts={determinants:0,reciprocalColumns:0,monotonicity:0,clusterGramEntries:0,clusterPredictors:0,endpoints:0,dilation:0,blankJets:0};
  function verify(a){
    let prev=1n,prevprev=1n;const v=inv(a,10);
    for(let J=1;J<=10;J++){
      const G=gram(a,J),D=det(G),R=Array.from({length:a.length-1},(_,k)=>Array.from({length:J},(_,i)=>{
        let s=i+1,t=0n,u=0n;
        for(let m=0;m<s;m++)t+=zero(a,k+s-m)*v[m];
        // independent finite convolution tail identity, v up to k+s
        const vv=inv(a,k+s);
        for(let m=s;m<=k+s;m++)u+=zero(a,k+s-m)*vv[m];
        assert(t===-u,"reciprocal tail column");counts.reciprocalColumns++;return t;
      }));
      const H=Array.from({length:J},(_,i)=>Array.from({length:J},(_,j)=>R.reduce((s,row)=>s+row[i]*row[j],i===j?1n:0n)));
      assert(D===det(H),"graph determinant");counts.determinants++;
      assert(D>=prev,"unit lower bound");if(J>1)assert(D*prevprev<=prev*prev,"prediction monotonicity");counts.monotonicity++;
      const bs=clusters(a,J-1),gs=bs.map(b=>gram(b.values,J));
      for(let i=0;i<J;i++)for(let j=0;j<J;j++){
        assert(G[i][j]===gs.reduce((s,g)=>s+g[i][j],0n),"orthogonal cluster split");counts.clusterGramEntries++;
      }
      let numerator=0n,denom=1n,end=0n;
      for(let l=0;l<bs.length;l++){
        const b=bs[l].values,d1=det(gs[l]),d0=det(gram(b,J-1));
        numerator=numerator*d0+d1*denom;denom*=d0;
        const x=b[0]**2n,y=b[b.length-1]**2n;end+=x>y?x:y;
      }
      assert(D*denom>=prev*numerator,"sum of block predictor minima");counts.clusterPredictors++;
      assert(D>=prev*end,"endpoint lower bound");counts.endpoints++;
      prevprev=prev;prev=D;
    }
  }
  for(let mask=0;mask<256;mask++){
    const a=[1n,...Array.from({length:8},(_,i)=>(mask>>i)&1?BigInt((i+mask)%5-2||3):0n)];verify(a);
  }
  for(let k=1;k<=12;k++)for(let p=2;p<=7;p++){
    const a=[1n,BigInt(k),-2n,1n],b=Array.from({length:3*p+1},(_,i)=>i%p===0?a[i/p]:0n);
    for(let J=1;J<=14;J++){
      const sizes=Array.from({length:p},(_,q)=>q>=J?0:1+Math.floor((J-1-q)/p));
      assert(det(gram(b,J))===sizes.reduce((s,l)=>s*det(gram(a,l)),1n),"dilation residue Gram");counts.dilation++;
    }
  }
  // exact scaled jets exp(-sum_{n<=L} z^n/n), L+1! normalization
  for(let L=1;L<=60;L++){
    let fac=[1n];for(let n=1;n<=L+3;n++)fac.push(fac[n-1]*BigInt(n));
    let a=[1n];for(let n=1;n<=L+3;n++){
      let x=0n;for(let m=1;m<=Math.min(n,L);m++)x-=a[n-m]*fac[n-1]/fac[n-m];a.push(x);
    }
    assert(a[1]===-1n,"linear jet");
    for(let n=2;n<=L;n++){assert(a[n]===0n,"locked zero");counts.blankJets++;}
    assert(a[L+1]===fac[L],"first repair coefficient");counts.blankJets++;
    assert(a[L+2]===-fac[L],"second repair coefficient");counts.blankJets++;
  }
  return counts;
}
console.log(JSON.stringify(replay()));
