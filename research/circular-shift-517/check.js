"use strict";
function runChecks(){
  const need=(x,m)=>{if(!x)throw Error(m)};
  const stats={phaseParseval:0,realDifference:0,unitChord:0,radialEnergy:0,rankGap:0,sharpChord:0};
  const sq=x=>x*x;
  for(const q of [3,5,7,11,13]) {
    const vec=()=>Array(q).fill(0n);
    const add=(a,e,v)=>{a[((e%q)+q)%q]+=v};
    const equal=(a,b)=>a.every((x,i)=>x-b[i]===a[0]-b[0]); // modulo 1+X+...+X^(q-1)
    for(let seed=1;seed<=30;seed++){
      const b=Array.from({length:q},(_,m)=>m===0?0n:BigInt((seed*(m+2)+m*m*3)%11-5));
      const g=b.slice(0,(q+1)/2);
      for(let step=0;step<q;step++){
        let lhs=vec(),rhs=vec();
        for(let t=0;t<q;t++)for(let m=1;m<q;m++)for(let n=1;n<q;n++)
          add(lhs,(t+step)*(m-n),b[m]*b[n]);
        rhs[0]=BigInt(q)*b.reduce((a,x)=>a+x*x,0n);
        need(equal(lhs,rhs),"complex phase Parseval");stats.phaseParseval++;
        lhs=vec();rhs=vec();
        for(let t=0;t<q;t++){
          let v=vec();
          for(let m=1;m<g.length;m++){
            add(v,(t+step)*m,g[m]);add(v,-(t+step)*m,g[m]);
            add(v,t*m,-g[m]);add(v,-t*m,-g[m]);
          }
          for(let i=0;i<q;i++)for(let j=0;j<q;j++)add(lhs,i+j,v[i]*v[j]);
        }
        for(let m=1;m<g.length;m++){
          let v=2n*BigInt(q)*g[m]*g[m];
          add(rhs,0,2n*v);add(rhs,step*m,-v);add(rhs,-step*m,-v);
        }
        need(equal(lhs,rhs),"real-part difference Parseval (four times)");stats.realDifference++;
      }
    }
  }
  for(let u=-5n;u<=5n;u++)for(let v=-5n;v<=5n;v++){
    let d=u*u+v*v;if(d===0n)continue;
    let a=u*u-v*v,b=2n*u*v,x=1n,y=0n,D=1n;
    for(let n=0;n<=30;n++){
      let z=sq(x-D)+sq(y);
      need(z<=4n*D*D,"unit chord cap");
      if(n>0)need(z*d*d<=BigInt(n*n)*D*D*(sq(a-d)+sq(b)),"telescoping chord");
      if(u===0n&&n%2===1){need(z===4n*D*D,"sharp antipodal");stats.sharpChord++;}
      stats.unitChord++;
      [x,y]=[x*a-y*b,x*b+y*a];D*=d;
    }
  }
  for(let r=1n;r<=4n;r++)for(let R=r+1n;R<=6n;R++)for(let m0=1;m0<=12;m0++)for(let seed=1;seed<=30;seed++){
    let Er=0n,ER=0n;for(let m=m0;m<=m0+9;m++){
      let c=BigInt((seed*(m+1)+m*m)%13-6);
      Er+=c*c*r**BigInt(2*m);ER+=c*c*R**BigInt(2*m);
    }
    need(Er*R**BigInt(2*m0)<=ER*r**BigInt(2*m0),"radial energy transport");stats.radialEnergy++;
  }
  for(let s=2;s<=20;s++)for(let seed=1;seed<=30;seed++){
    const n=[0];for(let j=1;j<s;j++)n.push(n[j-1]+1+(seed*j+j*j)%17);
    for(let i=0;i<s;i++)for(let j=i+1;j<s;j++){
      need(n[j]-n[i]>=j-i,"rank gap");stats.rankGap++;
    }
  }
  return stats;
}
console.log("PASS",JSON.stringify(runChecks()));
