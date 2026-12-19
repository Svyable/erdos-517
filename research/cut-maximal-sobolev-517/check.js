'use strict';
// Exact rational sampled regressions, not a continuum or kernel proof.
function check(){
 const assert=(b,s)=>{if(!b)throw Error(s)};
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let t=a%b;a=b;b=t}return a};
 const frac=(a,b=1n)=>{let g=gcd(a,b);return [a/g,b/g]};
 const add=([a,b],[c,d])=>frac(a*d+b*c,b*d);
 const le=([a,b],[c,d])=>a*d<=b*c;
 const max=(a,b)=>le(a,b)?b:a;
 const sq=x=>x*x;
 const ab=x=>x<0n?-x:x;
 const zero=()=>[0n,1n];
 const counts={fixtures:0,cuts:0,flow:0,directed:0,pairMax:0,shiftMax:0,divisor:0,correlation:0,tail:0,weighted:0,spikes:0};
 const radii=[[1,8],[1,4],[1,2],[2,3],[4,5],[9,10],[1,1],[10,9],[5,4],[3,2],[2,1],[4,1],[8,1]];
 function fixture(coeff){
  let N=coeff.length-1,S=coeff.map((a,i)=>a?i:-1).filter(i=>i>=0);
  if(S.length<2)return;
  counts.fixtures++;
  for(let C=0;C<N;C++){
   let L=S.filter(i=>i<=C),R=S.filter(i=>i>C);
   if(!L.length||!R.length)continue;
   counts.cuts++;
   let pairs=L.flatMap(i=>R.map(j=>({i,j,max:zero()})));
   let shifts=Array.from({length:N+1},()=>({count:0,max:zero()}));
   for(let {i,j} of pairs)shifts[j-i].count++;
   for(let [a0,b0] of radii){
    let a=BigInt(a0),b=BigInt(b0);
    let v=coeff.map((x,n)=>BigInt(x)*a**BigInt(n)*b**BigInt(N-n));
    let E=v.reduce((s,x)=>s+sq(x),0n),M=v.reduce((s,x,n)=>s+BigInt(n)*sq(x),0n),H=R.reduce((s,n)=>s+sq(v[n]),0n);
    let HM=R.reduce((s,n)=>s+BigInt(n)*sq(v[n]),0n);
    let flow=2n*(HM*E-H*M),fc=0n,dir=0n;
    let dA=Array(N+1).fill(0n),dsq=Array(N+1).fill(0n);
    for(let p of pairs){
     let {i,j}=p,w=sq(v[i])*sq(v[j]),der=2n*(BigInt(i+j)*E-2n*M)*w;
     fc+=2n*BigInt(j-i)*w;
     let side=(2n*M<=BigInt(2*C+1)*E)?-der:der;
     if(side>0n)dir+=side;
     p.max=max(p.max,frac(w,sq(E)));
     dA[j-i]+=2n*ab(v[i]*v[j]);dsq[j-i]+=w;
    }
    assert(flow===fc&&flow>=0n,"flow");counts.flow++;
    assert(dir<=flow*E,"directed derivative");counts.directed++;
    for(let d=1;d<=N;d++)if(shifts[d].count){
     assert(sq(dA[d])<=4n*BigInt(shifts[d].count)*dsq[d],"shift Cauchy");
     shifts[d].max=max(shifts[d].max,frac(sq(dA[d]),sq(E)));
    }
    for(let q=C+1;q<=N;q++){
     let norm=zero(),cross=zero(),tail=zero();
     for(let l=1;l*q<=N;l++){
      let d=l*q,tot=0n,x=0n,t=0n;
      for(let i=0;i+d<=N;i++){
       let w=v[i]*v[i+d];tot+=w;
       if(i<=C&&i+d>C)x+=w;
       if(i>C)t+=w;
      }
      assert(tot===x+t&&2n*ab(x)<=dA[d],"cross decomposition");counts.correlation++;
      assert(ab(t)<=H,"high-high Cauchy");counts.tail++;
      let den=sq(E)*BigInt(l*l);
      norm=add(norm,frac(2n*sq(tot),den));
      cross=add(cross,frac(2n*sq(x),den));
      tail=add(tail,frac(2n*sq(t),den));
     }
     assert(le(norm,add(frac(2n*cross[0],cross[1]),frac(2n*tail[0],tail[1]))),"weighted norm");
     assert(le(tail,frac(4n*sq(H),sq(E))),"tail primitive");
     counts.weighted++;
    }
   }
   let sum=zero();for(let p of pairs)sum=add(sum,p.max);
   assert(le(sum,frac(5n,4n)),"pair maximal");counts.pairMax++;
   let div=zero(),unweighted=zero();
   for(let d=1;d<=N;d++)if(shifts[d].count){
    let w=shifts[d].max;
    div=add(div,frac(w[0],w[1]*BigInt(shifts[d].count)));
    unweighted=add(unweighted,w);
   }
   assert(le(div,frac(5n))&&le(unweighted,frac(5n*BigInt(Math.min(L.length,R.length)))),"shift maximal");counts.shiftMax++;
   let B=zero();for(let q=1;q<=N;q++)for(let l=1;l*q<=N;l++){let w=shifts[l*q].max;B=add(B,frac(w[0],w[1]*BigInt(l*l)))}
   assert(le(B,frac(10n*BigInt(Math.min(L.length,R.length)))),"divisor sum");counts.divisor++;
  }
 }
 for(let N=1;N<=6;N++)for(let mask=1;mask<2**(N+1);mask++)fixture(Array.from({length:N+1},(_,i)=>(mask>>i)&1));
 let seed=92384;const rnd=()=>seed=(Math.imul(seed,1664525)+1013904223)>>>0;
 for(let t=0;t<40;t++){
  let N=7+rnd()%12;
  fixture(Array.from({length:N+1},(_,i)=>i===0||i===N?1:(rnd()%3?0:((rnd()%2)?1:-1)*(1+rnd()%9))));
 }
 for(let a=1n;a<=32n;a++){
  let M=2n**(8n*a),U=2n**(4n*a),V=2n**(2n*a);
  assert(a*a*U*U===a*a*M&&a*a*U<M,"spike tail majorant");
  assert(V*M>V*(M+a*a*U)/2n,"spike denominator");counts.spikes++;
 }
 return counts;
}
console.log(JSON.stringify(check()));
