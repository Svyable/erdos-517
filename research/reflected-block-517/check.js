function replay(){
  const D=12n, add=([a,b],[c,d])=>[a+c,b+d], mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], abs=x=>x<0n?-x:x;
  const sq=([a,b])=>a*a+b*b, l1=([a,b])=>abs(a)+abs(b);
  function sums(roots,N){let p=roots.map(()=>[1n,0n]),out=[];for(let j=0;j<=N;j++){out.push(p.reduce(add,[0n,0n]));p=p.map((z,i)=>mul(z,roots[i]));}return out;}
  let blocks=0, exactGaps=0, stop=0, masks=0;
  const fixtures=[[[12n,0n]],[[12n,0n],[-12n,0n]],[[12n,0n],[-12n,0n],[0n,12n],[0n,-12n]],[[6n,0n],[-12n,0n],[-12n,0n]],[[0n,0n],[3n,4n],[-3n,-4n]]];
  for(let t=1;t<=100;t++){let roots=[];for(let i=0;i<1+t%9;i++){let x=BigInt((t*13+i*7)%19-9),y=BigInt((t*11+i*3)%15-7);roots.push([x,y]);}fixtures.push(roots);}
  for(const roots of fixtures){
    if(roots.some(z=>sq(z)>D*D))throw Error("outside fixture");
    const m=BigInt(roots.length),p=sums(roots,55);
    for(let g=1;g<=8;g++){
      const Bden=m*D**BigInt(g-1);
      let Bnum=Bden;
      for(let j=1;j<g;j++)Bnum+=2n*l1(p[j])*D**BigInt(g-1-j);
      if(Bnum>BigInt(g)*Bden)Bnum=BigInt(g)*Bden;
      for(let k=1;k<=5;k++){
        const end=(k+1)*g-1;
        let lhs=0n;for(let j=k*g;j<=end;j++)lhs+=sq(p[j])*D**BigInt(2*(end-j));
        if(lhs*Bden>m*m*Bnum*D**BigInt(2*end))throw Error("block bound");
        blocks++;
        if(p.slice(1,g).every(z=>sq(z)===0n)){if(lhs>m*m*D**BigInt(2*end))throw Error("zero defect block");exactGaps++;}
      }
    }
  }
  // All quantities have a common denominator D^j. Raw first moment vanishes
  // for roots 2,-1,-1; the exterior root contributes the entire reflected defect.
  const raw=sums([[24n,0n],[-12n,0n],[-12n,0n]],4);
  const reflected=sums([[6n,0n],[-12n,0n],[-12n,0n]],4);
  if(sq(raw[1])!==0n || reflected[1][0]!==6n-24n)throw Error("reflection");
  for(let e=1n;e<=40n;e++)for(let y=-120n;y<=120n;y++){
    const excess=(-e-y)>0n?(-e-y):0n;
    if(4n*e*excess>y*y)throw Error("stop loss");
    if(2n*y < -e && 4n*y*y<e*e)throw Error("tail indicator");
    stop++;
  }
  for(let k=2;k<=400;k++){let count=0;for(let j=1;j<k;j++)if(4*j>=k&&4*j<=3*k)count++;
    if(count<Math.floor(k/2))throw Error("binomial root count");masks++;}
  return {fixtures:fixtures.length,blocks,exactGaps,stop,masks,reflection:1};
}
console.log('REFLECTED_BLOCK_CONTROL_PASS', replay());
