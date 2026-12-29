// Complementary pairs and three allowed spacings. No dependencies, imports, network or file access.
// All inequality checks use integers. Run with Node. See README.md for the reduction.
function check(ok, message) { if (!ok) throw Error(message) }
const min = (a,b) => a < b ? a : b, max = (a,b) => a > b ? a : b
const abs = x => x < 0n ? -x : x, sum = a => a.reduce((u,v) => u+v, 0n)
const ceilPos = (a,b) => (a+b-1n)/b
const lo = 18250n, hi = 18265n, den = 100000n
check(hi*5n < den && lo > 0n, "q range")

// A. Scale derivative for all complementary pairs in b = 1/4 ... 1.
function checkScale() {
  const S = 10n**12n, Q = [lo*S/den, hi*S/den]
  const Z = [0n,0n], one = [S,S], full = [0n,S]
  const plus = ([a,b],[c,d]) => [a+c,b+d]
  const sub = ([a,b],[c,d]) => [a-d,b-c]
  function mul([a,b],[c,d]) {
    const z = [a*c,a*d,b*c,b*d]
    return [z.reduce(min)/S-1n, z.reduce(max)/S+1n]
  }
  function inv([a,b]) {
    check(a>0n && b>=a, "positive denominator")
    return [S*S/b, S*S/a+1n]
  }
  function step([x,dx],bit,b) {
    const t = inv(plus(one,x)), v = mul(bit ? one : Q,t)
    const d = mul(v,sub(one,mul(mul(b,t),dx)))
    return [mul(b,v), [max(0n,d[0]), min(S,d[1])]]
  }
  const r = 6, size = 2**(2*r-1), eps = 2n*S/1000n
  let longest = 0
  for (let i=24; i<96; i++) {
    const b = [S*BigInt(i)/96n,ceilPos(S*BigInt(i+1),96n)]
    const cache = new Map()
    function ray(bits) {
      const key = bits.join("")
      if (!cache.has(key)) cache.set(key,bits.reduce((a,v) => step(a,v,b), [full,full]))
      return cache.get(key)
    }
    function site(w) {
      const [x,dx] = ray(w.slice(0,r)), [y,dy] = ray(w.slice(r).reverse())
      const f = inv(plus(one,plus(x,y))), g = mul(f,f)
      const df = mul(g,sub(Z,plus(dx,dy)))
      const dp = mul(g,sub(mul(plus(one,x),dy),mul(y,dx)))
      return {f,df,dp}
    }
    const weights = Array(2*size)
    for (let a=0; a<size; a++) {
      const bits = Array.from({length:2*r},(_,j) => (a>>(2*r-1-j))&1)
      const X = site(bits), Y = site(bits.map(t=>1-t))
      const [l,h] = sub(X.f,Y.f), [dl,dh] = sub(X.df,Y.df)
      const dFree = l>0n ? dl : h<0n ? -dh : min(dl,-dh)
      const dEdge = bits[r] ? sub(X.dp,Y.dp)[0] : sub(Y.dp,X.dp)[0]
      weights[a] = weights[2*size-1-a] = dFree+2n*dEdge
    }
    // Arc a goes from its 11-bit prefix to its 11-bit suffix.
    let v = Array(size).fill(0n)
    for (let it=1; it<=60; it++) {
      const nv = v.map((x,j) => min(x,min(
        v[2*j%size]+weights[2*j]-eps,
        v[(2*j+1)%size]+weights[2*j+1]-eps)))
      if (v.every((x,j) => x===nv[j])) { longest=Math.max(longest,it); break }
      v=nv
    }
    for (let a=0; a<2*size; a++)
      check(weights[a]>=eps+v[a>>1]-v[a%size], "scale box "+i+" arc "+a)
  }
  console.log("PASS scale: 72 boxes x 4096 arcs, derivative >= 1/1000. Max passes",longest)
}

// B. Order-four polynomial enclosures in z in [0,1] for q = (18250+15 z)/100000.
// A polynomial P has scaled coefficients a[i], absolute error at most r/S.
function checkGaps() {
  const S = 10n**24n, U = 24n*S
  const one = {a:[S,0n,0n,0n,0n],r:0n}
  const q = {a:[S*lo/den,S*(hi-lo)/den,0n,0n,0n],r:0n}
  const wild = {a:[S/2n,0n,0n,0n,0n],r:S/2n}
  const plus = (x,y) => ({a:x.a.map((v,i)=>v+y.a[i]),r:x.r+y.r})
  // Quotient only for exact denominators >= 1. Bound all residual coefficients
  // through degree 8, including the error of the integer quotient.
  function div(x,y) {
    const a=[]
    let rem=0n
    const floor = max(S,y.a[0]-sum(y.a.slice(1).map(abs))-y.r)
    check(y.a[0]>0n,"polynomial division")
    for (let i=0;i<=8;i++) {
      let t=i<=4 ? S*x.a[i] : 0n
      for (let j=Math.max(1,i-4);j<=Math.min(i,4);j++) t-=y.a[j]*a[i-j]
      if (i<=4) { a.push(t/y.a[0]); t-=a[i]*y.a[0] }
      rem+=abs(t)
    }
    return {a,r:ceilPos(rem+S*x.r+sum(a.map(abs))*y.r,floor)}
  }
  // Bernstein coefficients for absolute differences in units of 1/(12 S).
  function bound(x,y,upper) {
    const [a,b,c,d,e]=x.a.map((v,i)=>v-y.a[i]), u=12n*a, r=12n*(x.r+y.r)
    const t=[u,u+3n*b,u+6n*b+2n*c,u+9n*b+6n*c+3n*d,u+12n*(b+c+d+e)]
    if (upper) return t.map(z=>abs(z)+r)
    if (t.every(z=>abs(z)<=r)) return t.map(()=>0n)
    const sign=sum(t)>=0n ? 1n : -1n
    return t.map(z=>sign*z-r)
  }
  function word(g) {
    const w=[]
    let first=1
    for (const d of g) {
      for (let j=0;j<d;j++) w.push(first^(j%2))
      first=w[w.length-1]
    }
    return w
  }
  const step=(p,v)=>div(v?one:q,plus(one,p)), memo=new Map()
  function ray(bits) {
    const key=bits.join("")
    if (!memo.has(key)) memo.set(key,bits.reduce(step,wild))
    return memo.get(key)
  }
  // Sum the shift-equivalent site function over the edges in the central gap.
  function score(g,upper) {
    const w=word(g), m=(g.length-1)/2, d=g[m]
    const a=g.slice(0,m).reduce((x,y)=>x+y,0), b=a+d
    const baths=[]
    let spread=0n
    for (const flip of [0,1]) {
      let l=ray(w.slice(0,a).map(v=>v^flip))
      let r=ray(w.slice(b).reverse().map(v=>v^flip))
      spread=max(spread,2n*max(l.r,r.r))
      const x=[], rows=[]
      for (let i=a;i<b;i++) { x[i]=l; l=step(l,w[i]^flip) }
      for (let i=b-1;i>=a;i--) {
        r=step(r,w[i]^flip)
        const h=plus(one,plus(x[i],r))
        rows[i]={p:div(r,h),f:div(one,h)}
      }
      baths.push(rows)
    }
    let T=Array(5).fill(0n)
    for (let i=a;i<b;i++) {
      const X=baths[0][i],Y=baths[1][i]
      const p=bound(X.p,Y.p,upper), f=bound(X.f,Y.f,upper)
      T=T.map((v,k)=>v+2n*p[k]+f[k])
    }
    return {T,spread}
  }
  const G=[7,8,9], N=3**6, arcs=[], eta=U/10n**12n
  const ref=G.map(d=>score(Array(13).fill(d),false).T)
  const tails=G.map(d=>24n*BigInt(d)*4n*score(Array(7).fill(d),true).spread)
  check(ref[1].every(x=>3n*x>8n*U),"uniform C8 must exceed 1/3")
  for (let a=0;a<3*N;a++) {
    const g=Array.from({length:7},(_,i)=>7+Math.floor(a/3**(6-i))%3)
    const u=g[3]-7, v=g[4]-7
    const z=g.every(d=>d===g[3]) ? Array(5).fill(0n) :
      score(g,true).T.map((x,k)=>x-ref[u][k])
    const charge=u===v ? 0n : tails[u]+tails[v]+eta
    arcs.push({i:Math.floor(a/3), j:a%N, w:z.map(x=>x+charge)})
  }
  let longest=0
  for (let k=0;k<=4;k++) {
    const V=Array(N).fill(0n)
    for (let it=1;it<=N;it++) {
      let changed=false
      for (const {i,j,w} of arcs) {
        if (V[i]<V[j]+w[k]) { V[i]=V[j]+w[k]; changed=true }
      }
      if (!changed) { longest=Math.max(longest,it); break }
    }
    for (const {i,j,w} of arcs) check(w[k]<=V[i]-V[j],"gap arc "+i+" -> "+j)
  }
  console.log("PASS gaps: 729 vertices, 2187 arcs x 5 coefficients, interface charge >= 1e-12. Max passes",longest)
  console.log("Tail charges, in units of 1/(24 x 10^24):",tails.map(String))
}

checkScale()
checkGaps()

