console.log(JSON.stringify((function checker(){
  "use strict";
  function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a||1n}
  function R(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]}
  const Z=R(0),O=R(1);
  const add=(a,b)=>R(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]),div=(a,b)=>R(a[0]*b[1],a[1]*b[0]),pow=(a,n)=>R(a[0]**BigInt(n),a[1]**BigInt(n)),abs=a=>a[0]<0n?neg(a):a,le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a),sum=a=>a.reduce(add,Z);
  const fac=n=>{let v=1n;for(let j=2;j<=n;j++)v*=BigInt(j);return R(v)};
  function pmul(a,b){let c=Array(a.length+b.length-1).fill(Z);a.forEach((v,i)=>b.forEach((w,j)=>c[i+j]=add(c[i+j],mul(v,w))));return c}
  function evalp(a,x){return sum(a.map((v,j)=>mul(v,pow(x,j))))}
  function euler(a,k){return sum(a.map((v,n)=>mul(v,pow(R(n),k))))}
  function expjet(g,M){let a=[O];for(let n=1;n<=M;n++)a.push(div(sum(Array.from({length:n},(_,i)=>mul(mul(R(i+1),g[i+1]||Z),a[n-i-1]))),R(n)));return a}
  function logjet(a,M){let h=[Z],g=[Z];for(let n=1;n<=M;n++){h.push(sub(mul(R(n),a[n]||Z),sum(Array.from({length:n},(_,i)=>mul(a[i+1]||Z,h[n-i-1])))));g.push(div(h[n],R(n)))}return g}
  function solve(mat,vec){let a=mat.map((row,i)=>[...row,vec[i]]),n=a.length;for(let j=0;j<n;j++){let k=j;while(k<n&&eq(a[k][j],Z))k++;if(k===n)throw Error("singular");[a[j],a[k]]=[a[k],a[j]];let v=a[j][j];a[j]=a[j].map(x=>div(x,v));for(let i=0;i<n;i++)if(i!==j){let w=a[i][j];a[i]=a[i].map((x,l)=>sub(x,mul(w,a[j][l])))}}return a.map(row=>row[n])}
  let counts={fixtures:0,elementary:0,annihilation:0,cauchy:0,tail:0,lockedJets:0,eulerJets:0,sharpWall:0};
  function ck(v,key){if(!v)throw Error("failed "+key+" "+JSON.stringify(counts));counts[key]++}
  for(let m=1;m<=8;m++)for(let p=0;p<m;p++)for(let shift of [1,3,7]){
    let T=[O];for(let i=0;i<m;i++)T=pmul(T,[O,R(-1)]);T=pmul(T,[O,Z,R(2)]);let d=T.length-1;
    let J=Array.from({length:p},(_,i)=>d+shift+2*i),M=Math.max(d+shift,...J,4*p)+2;
    let Q=J.reduce((a,j)=>pmul(a,[O,R(-1,j)]),[O]),sig=sum(J.map(j=>R(1,j)));
    counts.fixtures++;
    for(let k=0;k<=p;k++){ck(eq(euler(T,k),Z),"annihilation");ck(le(mul(fac(k),abs(Q[k])),pow(sig,k)),"elementary")}
    ck(eq(sum(T.map((a,n)=>mul(a,evalp(Q,R(n))))),Z),"annihilation");
    for(let j of J)ck(eq(evalp(Q,R(j)),Z),"annihilation");
    if(p){let delta=mul(R(5),sig),v=O;for(let k=1;k<=p;k++)v=sub(v,mul(abs(Q[k]),div(mul(R(2),fac(k)),pow(delta,k))));ck(le(R(1,2),v),"cauchy")}
    let first=mul(pow(R(M+1,d+1),p),pow(R(1,2),M+1)),tot=Z;
    for(let n=M+1;n<=M+30;n++){let b=mul(abs(evalp(Q,R(n))),pow(R(1,2),n));tot=add(tot,b);ck(le(b,mul(first,pow(R(2,3),n-M-1))),"tail")}
    ck(le(tot,mul(R(3),first)),"tail");
    if(!p)continue;
    let S=Array(M+1).fill(Z);T.forEach((a,n)=>S[n]=a);J.forEach((j,i)=>S[j]=R(i+1,i+2));
    let g=logjet(S,M),j0=J[0],ns=Array.from({length:p},(_,i)=>M+1+i);
    let mat=Array.from({length:p},(_,i)=>ns.map(n=>pow(R(n),i+1)));
    let rhs=Array.from({length:p},(_,i)=>sub(i===0?R(j0):Z,euler(g,i+1)));
    let corr=solve(mat,rhs);ns.forEach((n,i)=>g[n]=corr[i]);
    let a=expjet(g,M);for(let n=0;n<=M;n++)ck(eq(a[n],S[n]),"lockedJets");
    let local=[Z];for(let k=1;k<=p;k++)local.push(div(euler(g,k),fac(k)));
    let jet=expjet(local,p);for(let k=0;k<=p;k++)ck(eq(mul(fac(k),jet[k]),pow(R(j0),k)),"eulerJets");
    ck(eq(sum(Q.map((q,k)=>mul(q,mul(fac(k),jet[k])))),Z),"sharpWall");
  }
  return counts;
})()));
