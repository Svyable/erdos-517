"use strict";
function runChecks(){
  function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a}
  class Q{constructor(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("denom");if(b<0n){a=-a;b=-b}let g=gcd(a,b);this.a=a/g;this.b=b/g}add(x){return new Q(this.a*x.b+x.a*this.b,this.b*x.b)}sub(x){return this.add(new Q(-x.a,x.b))}mul(x){return new Q(this.a*x.a,this.b*x.b)}div(x){return new Q(this.a*x.b,this.b*x.a)}pow(n){return new Q(this.a**BigInt(n),this.b**BigInt(n))}le(x){return this.a*x.b<=x.a*this.b}lt(x){return !x.le(this)}eq(x){return this.a===x.a&&this.b===x.b}abs(){return new Q(this.a<0n?-this.a:this.a,this.b)}}
  const q=(a,b=1)=>new Q(a,b),z=q(0),one=q(1),two=q(2),need=(v,msg)=>{if(!v)throw Error(msg)};
  const c=(a,b=z)=>[a,b],co=c(one),add=(x,y)=>c(x[0].add(y[0]),x[1].add(y[1])),sub=(x,y)=>c(x[0].sub(y[0]),x[1].sub(y[1])),mul=(x,y)=>c(x[0].mul(y[0]).sub(x[1].mul(y[1])),x[0].mul(y[1]).add(x[1].mul(y[0]))),cj=x=>c(x[0],z.sub(x[1])),scale=(x,t)=>c(x[0].mul(t),x[1].mul(t)),abs2=x=>x[0].pow(2).add(x[1].pow(2)),div=(x,y)=>scale(mul(x,cj(y)),one.div(abs2(y)));
  function pow(x,n){let y=co;for(let j=0;j<n;j++)y=mul(y,x);return y}
  const pts=[co,c(q(-1)),c(z,one),c(z,q(-1)),c(q(3,5),q(4,5)),c(q(1,2)),c(q(2,3),q(1,3)),c(q(99,100)),c(q(1,64))];
  let stats={distanceIdentity:0,kernelBounds:0,weightedCover:0,packetCollision:0,radialCertificates:0,nestedSupport:0,coprimeCertificates:0,negative:0};
  for(const x of pts)for(const y of pts){
    const v=mul(x,cj(y)),dist=abs2(sub(co,v));
    need(dist.eq(abs2(sub(x,y)).add(one.sub(abs2(x)).mul(one.sub(abs2(y))))),"distance identity");stats.distanceIdentity++;
    for(const s of [q(1,10),q(1,100),q(1,1000)])for(const L of [1,4,9]){
      const uv=scale(v,one.sub(s)),k=scale(div(pow(uv,L),sub(co,uv)),s);
      need(abs2(k).le(one),"global kernel bound");
      for(const delta of [q(1,4),q(1,2),one])if(two.mul(s).le(delta)){
        if(delta.pow(2).le(dist))need(abs2(k).le(two.mul(s).div(delta).pow(2)),"far kernel bound");
        else need(abs2(sub(x,y)).lt(delta.pow(2)),"near edge geometric bound");
        stats.kernelBounds++;
      }
    }
  }
  for(let mask=0;mask<512;mask++){
    const W=Array.from({length:3},(_,i)=>Array.from({length:3},(_,j)=>mask&(1<<(3*i+j))?1+(i+2*j)%4:0));
    const rows=W.map(r=>r.reduce((a,b)=>a+b,0)),cols=[0,1,2].map(j=>W.reduce((a,r)=>a+r[j],0));
    const usedI=new Set(),usedJ=new Set();
    for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(W[i][j]&&!usedI.has(i)&&!usedJ.has(j)){usedI.add(i);usedJ.add(j)}
    const h=usedI.size,total=rows.reduce((a,b)=>a+b,0),top=(a)=>a.slice().sort((x,y)=>y-x).slice(0,h).reduce((x,y)=>x+y,0);
    need(W.every((r,i)=>r.every((w,j)=>!w||usedI.has(i)||usedJ.has(j))),"maximal cover");
    need(total<=top(rows)+top(cols)&&total<=h*(Math.max(...rows)+Math.max(...cols)),"weighted matching budget");stats.weightedCover++;
  }
  const lcm=(a,b)=>a*b/Number(gcd(BigInt(a),BigInt(b)));
  function packet(A,B,L,u){let t=z;for(const [p,r,sg] of A)for(const [k,h,sh] of B){
    const step=lcm(p,k),m=step*Math.ceil(L/step),v=u.mul(r).mul(h);
    t=t.add(q(sg*sh*p*k).mul(v.pow(m)).div(one.sub(v.pow(step))));
  }return t}
  // Synthetic sample packets; not claimed to be the roots of the nested fixture below.
  for(let p=3;p<=6;p++)for(let d=p+2;d<=p+4;d++){
    const b=2*d,n=d+p,m=b+p-1,s=q(1,100000),u=one.sub(s);
    const A=[[p,one,1],[d,q(1,4),1]],B=[[p,one,1],[1,one,-1],[b,q(1,32),1]];
    const aa=s.mul(packet(A,A,n+1,u)).div(q(n*n)),bb=s.mul(packet(B,B,m+1,u)).div(q(m*m)),ab=s.mul(packet(A,B,m+1,u)).div(q(n*m));
    const ca=q(p,n*n),cb=q(p-1,m*m),cc=q(p-1,n*m);
    need(aa.sub(ca).abs().le(ca.div(q(10)))&&bb.sub(cb).abs().le(cb.div(q(10)))&&ab.sub(cc).abs().le(cc.div(q(10))),"boundary mass");
    need(z.lt(ab)&&q(p-2,p).mul(aa).mul(bb).le(ab.pow(2))&&ab.pow(2).le(aa.mul(bb)),"high correlation");
    stats.packetCollision++;
  }
  const mod=x=>Number((x%1009n+1009n)%1009n),trim=A=>{while(A.length&&!A.at(-1))A.pop();return A},inv=x=>{for(let a=1;a<1009;a++)if((a*x)%1009===1)return a;throw Error("mod inverse")};
  function rem(A,B){A=trim(A.slice());while(A.length>=B.length){const j=A.length-B.length,v=A.at(-1)*inv(B.at(-1))%1009;for(let i=0;i<B.length;i++)A[i+j]=(A[i+j]-v*B[i]+1009*1009)%1009;trim(A)}return A}
  function pgcd(A,B){A=trim(A.slice());B=trim(B.slice());while(B.length)[A,B]=[B,rem(A,B)];return A.length-1}
  for(let p=2;p<=6;p++)for(let d=p+2;d<=p+8;d++){
    const b=2*d,n=d+p,m=b+p-1,T=Array.from({length:n+1},()=>0n);
    T[0]=1n;T[p]=-1n;T[d]=4n**BigInt(d);T[n]=-T[d];
    const U=Array.from({length:m+1},(_,i)=>T[i]||0n);
    for(let k=0;k<p;k++)U[b+k]+=32n**BigInt(b);
    need(T.slice(d+1,n).every(x=>x===0n)&&U.slice(0,n+1).every((x,i)=>x===T[i])&&U.slice(n+1,b).every(x=>x===0n)&&U.slice(b).every(x=>x!==0n)&&m-b===p-1,"nested repair bandwidth");stats.nestedSupport++;
    let eps=0;
    for(let e=1;e<=10;e++){let V=U.slice();V[b]+=BigInt(e);if(pgcd(T.map(mod),V.map(mod))===0){eps=e;break}}
    need(eps>0&&mod(T[n])!==0&&mod(U[m])!==0,"coprime mod prime");stats.coprimeCertificates++;
    const rin=q(1,64),rout=q(1,16);
    const inner=one.sub(rin).mul(one.sub(q(4).mul(rin).pow(d))).sub(q(32).mul(rin).pow(b));
    const outer=q(32).mul(rout).pow(b).sub(one.add(rout).mul(one.add(q(4).mul(rout).pow(d))));
    for(const [r,margin] of [[rin,inner],[rout,outer]]){const Bmin=one.sub(r.pow(p)).div(one.add(r));need(q(eps).mul(r.pow(b)).lt(Bmin.mul(margin)),"strict Rouche certificate");stats.radialCertificates++}
  }
  for(let j=2;j<=50;j++){
    const p=4*j,d=j*j*p,n=d+p,m=2*d+p-1;
    need(q(p-1,p).lt(one)&&q(j-1,j).pow(2).lt(q(p-1,p))&&q(p-1,n).lt(q(1,j))&&p-1<p,"small matching and rank deficit");stats.negative++;
  }
  return stats
}
console.log("PASS", JSON.stringify(runChecks()));
