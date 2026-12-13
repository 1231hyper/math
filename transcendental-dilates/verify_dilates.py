"""Finite consistency checks for the paper on transcendental dilates.

The cardinalities, sizes, integer roots, and doubling comparisons use exact
integers.  The entropy and coupling checks use floating point.  None of the
asymptotic statements is inferred from this script.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import comb, factorial, fsum, gcd, lcm, log, prod, sqrt
from random import Random
from pathlib import Path
import sys
import json

EPS = 1e-9
LOG2 = log(2)
C = 1 + log(3)


def eta(x):
    return -x * log(x) if x > 0 else 0.0


def hb(x):
    return eta(x) + eta(1.0-x)


def entropy(counts):
    total = sum(counts)
    return fsum(eta(a / total) for a in counts)


def beta(d):
    return fsum(hb(i/d) for i in range(1, d))


def shifted(a, b):
    return (a[0],) + tuple(x+y for x, y in zip(a[1:], b[:-1])) + (b[-1],)


def ordinary(a, b):
    return tuple(x+y for x, y in zip(a, b))


def card(B, C, shifted_sum=True):
    add = shifted if shifted_sum else ordinary
    return len({add(a, b) for a in B for b in C})


def downset(B):
    m = len(next(iter(B)))
    for j in reversed(range(m)):
        counts = Counter(x[:j] + x[j+1:] for x in B)
        B = {z[:j] + (u,) + z[j:] for z, n in counts.items() for u in range(n)}
    for x in B:
        for j, a in enumerate(x):
            if a:
                assert x[:j]+(a-1,)+x[j+1:] in B
    return B


def profile(B):
    h, q, laws = [0.], [0.], [[(Counter({0: 1}), 1)]]
    m = len(next(iter(B)))
    for j in range(m):
        fibers = defaultdict(Counter)
        for x in B:
            fibers[x[:j]][x[j]] += 1
        h.append(fsum(sum(d.values())*entropy(d.values()) for d in fibers.values()) / len(B))
        q.append(1 - sum(max(d.values()) for d in fibers.values()) / len(B))
        laws.append([(d, sum(d.values())/len(B)) for d in fibers.values()])
    return h + [0.], q + [0.], laws + [laws[0]]


def independent(ent1, ent2):
    res = []
    for a, weights_a in ent1:
        for b, weights_b in ent2:
            sums = Counter()
            for x, sx in a.items():
                for y, sy in b.items():
                    sums[x+y] += sx*sy
            res.append(weights_a*weights_b*entropy(sums.values()))
    return fsum(res)


def optimum(h, g, q, r):
    # Maximize a*h+(1-a)*g+q*eta(a)+r*eta(1-a) by a derivative bisection.
    def f(t):
        return t*h+(1-t)*g+q*eta(t)+r*eta(1-t)

    lo, hi = 0., 1.
    for _ in range(50):
        t = (lo + hi) / 2
        if h-g-q*(1+log(t))+r*(1+log(1-t)) > 0:
            lo = t
        else:
            hi = t
    return max(h, g, f((lo+hi)/2))


def verify_profile(B, isdown):
    n = len(B)
    L = log(n)
    E, F = log(card(B, B, False)/n), log(card(B, B)/n)
    h, q, laws = profile(B)
    Q, W = fsum(q), fsum(x*y for x, y in zip(h, q))
    assert abs(fsum(h)-L) < EPS
    assert F+EPS >= max(h)
    assert min(E, F)+EPS >= Q*LOG2
    assert L-W <= min(E, 2*F)+2*C*Q+EPS
    assert L*LOG2 <= E*(F+3*LOG2)+EPS
    best, independent_h = [], []
    for j in range(1, len(h)):
        g = optimum(h[j], h[j-1], q[j], q[j-1])
        best.append(g)
        J = independent(laws[j], laws[j-1])
        independent_h.append(J)
        I, p, r = J-h[j], 1-q[j], q[j-1]
        assert I+EPS >= max(0., h[j-1]-h[j], p*h[j-1]-C*(q[j]+r))
        if isdown:
            assert I+EPS >= p*h[j-1]-LOG2*(q[j]+r-q[j]*r)
            assert I+EPS >= p*(h[j-1]-eta(r)-r)
            assert I+EPS >= p*r/12
            assert I+EPS >= p*(h[j-1]-hb(r))-r*hb(p)
    for i in range(len(h)):
        assert fsum(independent_h[:i]+best[i:]) <= F+L+EPS
    if isdown:
        rev = {tuple(reversed(a)) for a in B}
        hr, qr, _ = profile(rev)
        assert qr[::-1] == q
        assert L-W <= E+LOG2*(2*Q-fsum(x*x for x in q))+EPS
        assert L*LOG2+LOG2**2*fsum(x*x for x in q) <= E*(F+3*LOG2)+EPS
        assert card(rev, rev) == card(B, B)
        assert sum(2**sum(v>0 for v in a) for a in B) <= card(B, B, False)
        for i in range(1, len(h)-1):
            fiber = {a for a in B if a[i-1] == 0}
            hh, qq, _ = profile(fiber)
            assert len(fiber)*len({x[i-1] for x in B}) <= card(B,B,False)
            assert fsum(abs(h[j]-hh[j-1]) for j in range(1,len(h))) <= 2*F+log(n/len(fiber))+EPS
            avh = [(x+y)/2 for x,y in zip(h,hh)]
            avq = [(x+y)/2 for x,y in zip(q,qq)]
            gain = (fsum(h[:i])-fsum(hh[:i]))/2
            # Two orientations, retaining the B input through step i.
            correction = 0.
            for j in range(i+2,len(h)):
                correction += optimum(avh[j],avh[j-1],avq[j],avq[j-1])-avh[j]
            lhs = .5*log(card(B,fiber)*card(fiber,B)/(n*len(fiber)))
            assert gain+correction <= lhs+EPS
            assert lhs <= F+.5*log(n/len(fiber))+EPS
            # Same observation about arbitrary coordinate orders for B+B.
            marginal = entropy(Counter(x[i-1] for x in B).values())
            assert (1-q[i])*marginal <= E-LOG2*(Q-q[i])+2*C*q[i]+EPS
    return F


def verify_finite():
    count, ideals = 0, set()
    for side, dimension in [(3,2), (2,3)]:
        domain = list(product(range(side), repeat=dimension))
        for mask in range(1, 1 << len(domain)):
            B = {x for k,x in enumerate(domain) if (mask >> k) & 1}
            compressed = downset(B)
            assert len(B) == len(compressed)
            assert card(compressed,compressed) <= card(B,B)
            assert card(compressed,compressed,False) <= card(B,B,False)
            verify_profile(B,False)
            ideals.add(tuple(sorted(compressed)))
            count+=1
    rng = Random(101)
    for m in range(2,8):
        for _ in range(14):
            domain = [tuple(rng.randrange(-3,5) for _ in range(m)) for _ in range(27)]
            B = set(domain[:rng.randrange(3,27)])
            compressed = downset(B)
            assert card(compressed,compressed) <= card(B,B)
            assert card(compressed,compressed,False) <= card(B,B,False)
            verify_profile(B, False)
            ideals.add(tuple(sorted(compressed)))
            count+=1
    for rows in sorted(ideals):
        verify_profile(set(rows), True)
    return dict(all_nonempty_subsets_3x3_and_binary_cube=511+255,
                tested_including_seeded_sets=count, downsets=len(ideals))


def integer_root_quotient(n, denom, d):
    lo = 0
    hi = 1 << ((n.bit_length()-denom.bit_length()+1)//d+1)
    while lo+1 < hi:
        z = (lo+hi)//2
        if z**d*denom <= n:
            lo = z
        else:
            hi = z
    assert lo**d*denom <= n < (lo+1)**d*denom
    return lo


def box(n, d):
    if d == 1:
        return [n]
    row = [comb(d-1,i) for i in range(d)]
    P = prod(row)
    k = 2 if d>=4 else 1
    lengths = [integer_root_quotient(n*c**d,P,d) if i!=k else 1
               for i,c in enumerate(row)]
    other = prod(lengths)
    lengths[k] = (n+other-1)//other
    assert prod(lengths) >= n > prod(lengths)-other
    assert prod(2*l-1 for l in lengths) <= n*(2**d)
    return lengths


def verify_boxes():
    rng = Random(10091)
    count, largest = 0, 0
    for n in range(2,2001):
        for d in range(1, int(sqrt(2*log(n)))+1):
            box(n,d)
            count += 1
    rows=[]
    for d in [2,3,4,6,8,12,16,24,32,48,64,96]:
        r = [0]+[comb(d-1,i) for i in range(d)]+[0]
        P = prod(r[1:-1])
        nextP = prod(comb(d,i) for i in range(d+1))
        assert Fraction(nextP,P) == Fraction(d**d,prod(range(1,d+1)))
        for j in range(1,d+1):
            assert (Fraction(r[j],r[j]+r[j-1])+Fraction(r[j],r[j]+r[j+1])
                    == Fraction(d+1,d))
        assert abs(log(nextP)-(1+1/d)*log(P)-beta(d)) < 1e-8
        for extra in [0,1,3,11,25]:
            bits = int((.5*d*d+extra)/LOG2)+1
            n = (1<<bits)+rng.getrandbits(bits-1)
            m = box(n,d)
            size = m[0]*m[-1]*prod(a+b-1 for a,b in zip(m,m[1:]))
            padded = m[0]*m[-1]*prod(a+b for a,b in zip(m,m[1:]))
            assert size <= padded
            count += 1
            largest=max(largest,n.bit_length())
            R=sqrt(2*log(n))
            val=log(size)-log(n)
            if extra==0:
                rows.append(dict(d=d,R=round(R,8),F_for_box_before_deleting=round(val,9),
                                 R_times_remainder=round(R*(val-R)+log(R)/6,9)))
    return dict(exact_integer_constructions=count,largest_n_bits=largest,examples=rows)


def layer_sizes(lengths):
    m = len(lengths)
    # Layer index is the high coefficient. Intervals all start at zero.
    summed = sum(max(lengths[i]+lengths[k-i]-1 for i in range(m) if 0<=k-i<m)
                 for k in range(2*m-1))
    shifted_sum = m*sum(lengths)+max(lengths)*(sum(lengths)-m)
    return summed, shifted_sum


def verify_layers():
    count, checked_paths, explicit = 0,0,0
    for m in range(1,31):
        for n in range(m,m+75*m):
            b,r=divmod(n,m)
            lengths=[b+int(i<r) for i in range(m)]
            ordinary_size,shifted_size = layer_sizes(lengths)
            assert m*ordinary_size <= (4*m-2)*n
            assert m*shifted_size >= n*n
            assert shifted_size <= m*(b+1)*(b+m)
            if m<=5 and n<=38:
                pts={(a,j) for j,size in enumerate(lengths) for a in range(size)}
                assert ordinary_size == card(pts,pts,False)
                assert shifted_size == card(pts,pts)
                explicit+=1
            count+=1
    for m in range(1,8):
        for lengths in product(range(1,5), repeat=m):
            ordinary_size,_ = layer_sizes(lengths)
            assert m*(ordinary_size+2*m-1) >= (4*m-2)*sum(lengths)
            checked_paths+=1
    return dict(balanced_layer_sequences=count,explicitly_enumerated_shift_sums=explicit,
                arbitrary_layer_sequences=checked_paths)


def verify_mesh():
    # A diagnostic for the two logarithmic corrections, with no extrapolation.
    rows=[]
    for d in [16,64,256,1024,4096,16384]:
        bounds=[]
        for w1,wd in product([.5,1.],repeat=2):
            T = log(d)
            v = [w1]+[1.]*(d-2)+[wd]
            s=fsum(v)
            x=0.
            vals=[]
            for j,width in enumerate(v):
                vals.append(eta((s-x)/s)+eta((x+width)/s))
                x+=width
            value=fsum(vals)
            err=s*(value-s/2)+log(s)/6-(w1*(1-w1)+wd*(1-wd))*log(s)/2
            bounds.append(err)
        rows.append(dict(d=d,min_scaled_remainder=round(min(bounds),7),
                         max_scaled_remainder=round(max(bounds),7),
                         unit_mesh_scaled_remainder=round(d*(beta(d)-d/2)+log(d)/6,7)))
    return rows


def verify_couplings():
    """Find feasible couplings witnessing the scalar inequalities.

    Greedy transport with an exact assignment oracle and a line search.
    This is a numerical lower bound on the largest attainable entropy.
    No optimizer or convergence claim is used in the proof.
    """
    import numpy as np
    from scipy.optimize import linear_sum_assignment

    def H(s):
        pos=s[s>0]
        return -float(pos@np.log(pos))

    rng=Random(20261213)
    maxrounds=0
    for trial in range(230):
        denom=rng.randint(5,32)
        x=np.array([rng.randrange(rng.randint(1,9)) for _ in range(denom)])
        y=np.array([rng.randrange(rng.randint(1,9)) for _ in range(denom)])
        if trial%4==0:
            y=x.copy()
        if trial%7==0:
            x[:denom//2]=0
        sums=x[:,None]+y[None,:]
        p=np.bincount(x)/denom
        r=np.bincount(y)/denom
        pp,pr=max(p),max(r)
        reference=optimum(H(p),H(r),1-pp,1-pr)
        for a in [0.5,0.1,0.9,0.001,0.999]+[k/80 for k in range(1,80)]:
            common=(1-a)*H(p)+a*H(r)+hb(a)
            mass=(1-a)*pp+a*pr
            reference=max(reference,common-mass*hb(a*pr/mass),
                          common-a*(1+log(1+pp/a)),
                          common-(1-a)*(1+log(1+pr/(1-a))))
        s=np.bincount(sums.ravel())/denom**2
        for it in range(80):
            if H(s)+1e-10 >= reference:
                break
            ix,jx=linear_sum_assignment(np.log(s[sums]))
            towards=np.bincount(sums[ix,jx], minlength=len(s))/denom
            change=towards-s
            lo,hi=0.,1.
            for _ in range(44):
                t=.5*(lo+hi)
                v=s+t*change
                ww=v>0
                if float(change[ww]@np.log(v[ww])) < 0:
                    lo=t
                else:
                    hi=t
            s=s+.5*(lo+hi)*change
        assert H(s)+1e-9 >= reference,(x,y,H(s),reference)
        maxrounds=max(maxrounds,it)
    return dict(input_pairs=trial+1,max_assignment_steps=maxrounds)


def vector_sum_cardinality(points, sites, increments, p):
    # The finite field case uses arithmetic of coefficients modulo p.
    new = lambda a, b: tuple(x+y for x, y in zip(a,b))
    outputs = {new(a,u) for a in sites for u in increments}
    index = {a:i for i,a in enumerate(sorted(outputs))}
    values = {(0,)*len(outputs)}
    for u in increments:
        loc = [index[new(a,u)] for a in sites]
        delta = []
        for row in points:
            d = [0]*len(index)
            for i,t in zip(loc,row):
                d[i]=t
            delta.append(tuple(d))
        if p:
            values = {tuple((x+y)%p for x,y in zip(a,b)) for a in values for b in delta}
        else:
            values = {new(a,b) for a in values for b in delta}
    return len(values)


def verify_several():
    rng = Random(137)
    count = Counter()
    for k in (2,3):
        r = k/(k-1)
        origin = (0,)*k
        steps = [tuple(int(j==i) for j in range(k)) for i in range(k)]
        V = 1/factorial(k)
        Csim = V*fsum(1/j for j in range(2,k+2))
        for p in (0,2,3,5):
            for trial in range(38):
                sites = sorted(rng.sample(list(product(range(3),repeat=k)), rng.randint(2,6)))
                pts = {tuple(rng.randrange(p) if p else rng.randint(-2,4) for _ in sites)
                       for _ in range(rng.randint(3,7))}
                if len(pts)<2:
                    continue
                h,q,laws = profile(pts)
                E = log(vector_sum_cardinality(pts,sites,[origin,origin],p)/len(pts))
                F = [log(vector_sum_cardinality(pts,sites,[origin,u],p)/len(pts))
                     for u in steps]
                joint = log(vector_sum_cardinality(pts,sites,[origin]+steps,p)/len(pts))
                assert E <= 4*min(F)+EPS
                assert joint+EPS >= max(F)
                Z = fsum(v**r for v in h)
                assert prod(F)+EPS >= Z**(k-1)
                assert joint+EPS >= k*V**(1/k)*Z**(1-1/k)
                for j in range(k):
                    maxima = defaultdict(float)
                    for a,x in zip(sites,h[1:-1]):
                        y = a[:j]+a[j+1:]
                        maxima[y] = max(maxima[y],x)
                    assert F[j]+EPS >= sum(maxima.values())
                if not p:
                    W = sum(a*b for a,b in zip(h,q))
                    G = sum((a-b)*b**(1/k) for a,b in zip(h,q))
                    assert E*prod(F)+EPS >= LOG2*W**k
                    assert E*prod(F)+EPS >= LOG2*max(0.,log(len(pts))-3*E)**k
                    pts0=downset(pts)
                    h0,q0,_=profile(pts0)
                    W0=fsum(x*y for x,y in zip(h0,q0))
                    E0=log(vector_sum_cardinality(pts0,sites,[origin,origin],0)/len(pts))
                    assert E0 <= E+EPS
                    assert W0+3*E0+EPS >= log(len(pts))+LOG2*fsum(x*x for x in q0)
                    for u, cost in zip(steps,F):
                        assert log(vector_sum_cardinality(pts0,sites,[origin,u],0)/len(pts)) <= cost+EPS
                    count['compressed_profiles']+=1
                    assert joint+EPS >= (k+1)*(Csim*G**k)**(1/(k+1))
                    for w0 in (0.,0.75,2.):
                        w = [rng.uniform(.25,2.) for _ in F]
                        cb = prod(w)*(w0*LOG2+sum(w)/2)
                        assert w0*E+sum(t*f for t,f in zip(w,F))+EPS >= (k+1)*(cb*G**k)**(1/(k+1))
                else:
                    unit=log(p)
                    costs=[]
                    for v,li in zip(h,laws):
                        cost=0.
                        for a,wa in li:
                            for b,wb in li:
                                sums=Counter()
                                for x,u in a.items():
                                    for y,t in b.items():
                                        sums[(x+y)%p] += u*t
                                gain=entropy(sums.values())-entropy(a.values())
                                rhs=(1-max(b.values())/sum(b.values()))*(unit-entropy(a.values()))/(4*p**3)
                                assert gain+EPS>=rhs
                                cost+=wa*wb*gain
                        assert (1+4*p**3*(1+2*C/unit))*cost+EPS >= v*(1-v/unit)
                        costs.append(cost)
                    assert sum(costs)<=E+EPS
                    assert Z+EPS >= unit**(r-1)*sum(x*x/unit for x in h)
                count['characteristic_'+str(p)]+=1
    return dict(count)


def verify_shape_formulas():
    # Exact predecessor counts, multinomial weights, and the effects
    # of cutting off the last layer of a simplex in characteristic p.
    tested, partial, exact = 0,0,0
    records=[]
    for k in (2,3,4):
        orig=(0,)*k
        inc=[orig]+[tuple(int(i==j) for i in range(k)) for j in range(k)]
        volume=1/factorial(k)
        integral=volume*sum(1/i for i in range(2,k+2))
        max_m={2:38,3:15,4:9}[k]
        prev={orig:1}
        for m in range(1,max_m+1):
            cur=Counter()
            for a,b in prev.items():
                for v in inc:
                    cur[tuple(x+y for x,y in zip(a,v))]+=b
            assert len(cur)==comb(m+k,k)
            assert sum(cur.values())==(k+1)**m
            for a,b in cur.items():
                assert b*factorial(m-sum(a))*prod(factorial(x) for x in a)==factorial(m)
            for a,b in prev.items():
                assert sum(Fraction(b,cur[tuple(x+y for x,y in zip(a,v))])
                           for v in inc)==Fraction(m+k,m)
                exact+=1
            entropy_sum=fsum(eta((m-sum(a))/m)+sum(eta(i/m) for i in a) for a in cur)
            assert abs(fsum(map(log,cur.values()))-(1+k/m)*fsum(map(log,prev.values()))-entropy_sum)<1e-7
            if m==max_m:
                records.append(dict(k=k,layer=m,integral=round(integral,9),
                                    mesh_mean=round(entropy_sum/m**k,9)))
            layer=sorted(set(cur)-set(prev))
            for cap in sorted({1,len(layer)//2,len(layer)-1,len(layer)}):
                S=set(prev).union(layer[:cap])
                T={tuple(i+j for i,j in zip(a,v)) for a in S for v in inc}
                assert set(cur)<=T
                assert len(layer)<=len(T)-len(S)<=len(layer)+(k-1)*(m+1)**(k-2)
                partial+=1
            prev=cur
            tested+=1
    return dict(checked_layers=tested,input_weight_identities=exact,
                truncated_simplexes=partial,endpoint_samples=records)


def verify_transport():
    """Two-dimensional quadrature on each cell, including gaps.

    The entropy-weighted target is inverted by bisection using analytic
    antiderivatives.  The Jacobian product is also estimated by central
    differences.  These are numerical tests, not interval certificates.
    """
    import numpy as np

    def J(x):
        return x*x*(.25-.5*log(x)) if x>0 else 0.

    def J2(x):
        return x**3*(5/36-log(x)/6) if x>0 else 0.

    def Jx(x):
        return x**3*(1/9-log(x)/3) if x>0 else 0.

    def inv(cdf,u,bound=1.):
        if u<=0:
            return 0.
        if u>=1:
            return bound
        lo=0.
        hi=bound
        for _ in range(50):
            v=(hi+lo)/2
            if cdf(v)<u:
                lo=v
            else:
                hi=v
        return (hi+lo)/2

    rng=Random(211)
    nodes,weights=np.polynomial.legendre.leggauss(24)
    quad=list(zip(((nodes+1)/2).tolist(),(weights/2).tolist()))
    diagnostics=[]
    for simplex in (False,True):
        integ=5/12 if simplex else 1.
        if simplex:
            def cdf1(x):
                return (J(x)-Jx(x)+2*(J2(1)-J2(1-x)))/integ

            def second(x,v):
                r=1-x
                return inv(lambda y:(eta(x)*y+J(y)+J(r)-J(r-y))/(eta(x)*r+2*J(r)),v,r)

            def B(x,y):
                return eta(x)+eta(y)+eta(1-x-y)
        else:
            def cdf1(x):
                return J(x)+J(1)-J(1-x)+.5*x

            def second(x,v):
                return inv(lambda y:(hb(x)*y+J(y)+J(1)-J(1-y))/(hb(x)+.5),v)

            def B(x,y):
                return hb(x)+hb(y)

        assert abs(cdf1(0))<EPS and abs(cdf1(1)-1)<EPS
        cases,sites,err=0,0,0.
        for _ in range(12):
            height={}
            for i,j in product(range(5),range(6)):
                if (i!=2 and rng.random()<.62) or (i,j)==(1,1):
                    q=rng.uniform(.3,.999)
                    h=rng.uniform(1.,12.)-log(1-q)
                    height[i,j]=(h,q)
            g={a:(h-q)*sqrt(q) for a,(h,q) in height.items()}
            G=sum(g.values())
            col=[sum(g.get((i,j),0.) for j in range(6)) for i in range(5)]
            total=0.
            for (i,j),(h,q) in height.items():
                a=sum(col[:i])/G
                b=col[i]/G
                r=sum(g.get((i,s),0.) for s in range(j))/col[i]
                z=g[i,j]/col[i]
                assert abs(b*z-g[i,j]/G)<EPS
                x0=inv(cdf1,a)
                x1=inv(cdf1,a+b if i<4 and sum(col[i+1:])>0 else 1.)
                y0=y1=0.
                for t,w in quad:
                    x=inv(cdf1,a+b*t)
                    y0+=w*second(x,r)
                    y1+=w*second(x,min(1.,r+z))
                if simplex:
                    assert x0+y0<=1+1e-7
                    penalty=eta(1-x0-y0)+eta(x1)+eta(y1)
                else:
                    penalty=eta(1-x0)+eta(x1)+eta(1-y0)+eta(y1)
                divergence=x1-x0+y1-y0
                local=h*divergence+q*penalty
                assert local+1e-6 >= 3*(integ/G)**(1/3)*g[i,j]
                total+=local
                t,u=rng.uniform(.25,.75),rng.uniform(.25,.75)
                d=2e-5
                x=inv(cdf1,a+b*t)
                y=second(x,r+z*u)
                dx=(inv(cdf1,a+b*(t+d))-inv(cdf1,a+b*(t-d)))/(2*d)
                dy=(second(x,r+z*(u+d))-second(x,r+z*(u-d)))/(2*d)
                ratio=B(x,y)*dx*dy*G/(integ*g[i,j])
                err=max(err,abs(ratio-1))
                assert abs(ratio-1)<1e-5
                sites+=1
            assert total+1e-6>=3*integ**(1/3)*G**(2/3)
            cases+=1
        diagnostics.append(dict(domain='simplex' if simplex else 'square',arrays=cases,
                                cells=sites,max_relative_Jacobian_error=round(err,12)))
    return diagnostics


def verify_common_space():
    # The rational basis is 1, sqrt(2), sqrt(3), sqrt(6), with 1 or 2 copies.
    # Coordinate subspaces can be encoded as sets of basis indices.
    rng=Random(481)
    count=edges=0
    for copies in (1,2):
        d=4*copies
        A={tuple(rng.randrange(3) for _ in range(d)) for _ in range(18)}
        def multiply(point,axis):
            fac=2 if axis==1 else 3
            return tuple(point[j^axis]*(1 if j&axis else fac) for j in range(d))

        def translates(W):
            idx=[j for j in range(d) if j not in W]
            return len({tuple(x[j] for j in idx) for x in A})

        ratios={t:Fraction(len({ordinary(x,multiply(y,t)) for x in A for y in A}),len(A))
                for t in (1,2)}
        for mask in range(1<<d):
            V={i for i in range(d) if mask&(1<<i)}
            moved=lambda W,s:{i^s for i in W}
            nodes={0}
            children=defaultdict(list)
            U=V.copy()
            while True:
                e=next(((b,t) for b in sorted(nodes) for t in (1,2)
                        if not U<=moved(V,b^t)),None)
                if e is None:
                    break
                b,t=e
                nodes.add(b^t)
                children[b].append(b^t)
                U&=moved(V,b^t)
            assert U==set.intersection(*(moved(V,b) for b in range(4)))
            assert len(U)%4==0
            seq=[0]
            def walk(u):
                for v in children[u]:
                    seq.append(v)
                    walk(v)
                    seq.append(u)
            walk(0)
            W=V
            bound=translates(V)
            assert len(seq)-1<=2*len(V)
            for pre,post in reversed(list(zip(seq,seq[1:]))):
                axis=pre^post
                S=moved(W,axis)
                assert translates(S)<=translates(W)*ratios[axis]
                assert translates(S&V)<=translates(S)*translates(V)
                W=S&V
                bound=bound*translates(V)*ratios[axis]
                edges+=1
            assert W==U
            assert translates(U)<=bound
            count+=1
    return dict(coordinate_subspaces=count,edge_traversals=edges)


def labeled_entropy(pairs):
    # pairs = [(label, outcome), ...], with repetitions.
    fibers=defaultdict(Counter)
    n=0
    for lab,value in pairs:
        fibers[lab][value]+=1
        n+=1
    return sum(sum(d.values())*entropy(d.values()) for d in fibers.values())/n


def verify_integer_coefficients():
    rng=Random(1619)
    tuples=[(2,-3),(1,7),(-2,5,3),(6,10,-15),(1,1),(-4,3,6)]
    checked=refinements=preimage=0
    for trial in range(27):
        A=sorted(set(rng.sample(range(-13,15),rng.randint(3,8))))
        n=len(A)
        L=log(n)
        groups={d for d in range(1,max(A)-min(A)+1)
                if any(x!=y and (x-y)%d==0 for x in A for y in A)}
        groups.add(0)

        def tag(x,d):
            return x%d if d else x

        def gain(d):
            h=labeled_entropy((tag(x,d),x) for x in A)
            z=labeled_entropy(((tag(x,d),tag(y,d)),x+y) for x in A for y in A)
            return z-h,L-h

        costs={d:gain(d) for d in groups}
        for theta in (.03,.27,.6,.86,1.15):
            d=min(sorted(groups),key=lambda v:costs[v][0]+theta*costs[v][1])
            if not d:
                continue
            for u in range(1,19):
                h=labeled_entropy((x%d,x%(u*d)) for x in A)
                e=labeled_entropy(((x%d,y%d),(x+y)%(u*d)) for x in A for y in A)-h
                assert e<=theta*h+EPS
                assert e<=gain(d)[0]-gain(u*d)[0]+EPS
                refinements+=1
        for coeff in tuples:
            M=lcm(*map(abs,coeff))
            m=[M//abs(a) for a in coeff]
            sums={sum(a*x for a,x in zip(coeff,row)) for row in product(A,repeat=len(coeff))}
            G=log(len(sums)/n)
            for d in sorted(groups-{0})[:6]:
                h=labeled_entropy((x%d,x%(M*d)) for x in A)
                assert h<=min(log(M),len(coeff)*G)+EPS
                R=Counter(x%(M*d) for x in A)
                freq=[Counter(x%(d*b) for x in A) for b in m]
                residual=Counter()
                uniform_cost=[]
                for row in product(R,repeat=len(coeff)):
                    residue=sum(a*x for a,x in zip(coeff,row))%(M*d)
                    weight=prod(R[x] for x in row)
                    residual[residue]+=weight
                    total=sum(fr[x%(b*d)] for fr,x,b in zip(freq,row,m))
                    uniform_cost.append(weight*log(total-len(coeff)+1))
                    preimage+=weight
                assert entropy(residual.values())+EPS>=entropy(R.values())
                assert log(len(sums))+EPS >= entropy(R.values())+sum(uniform_cost)/n**len(coeff)
                checked+=1
    return dict(modulus_and_fiber_tests=checked,refinement_tests=refinements,
                input_tuples_counted_with_multiplicity=preimage)


def verify_algebraic():
    # Let xi^2=u*xi+v, in the basis (1,xi). We work in varying
    # rectangular lattices Gamma=a Z x b Z, usually not xi-invariant.
    rng=Random(1701)
    checks=0
    collisions=0
    for u,v in [(0,2),(1,1),(2,-4),(-2,2),(0,-3)]:
        T=lambda x:(v*x[1],x[0]+u*x[1])
        for a,b in product(range(1,6),repeat=2):
            A=sorted({(a*rng.randrange(-3,5)+rng.randrange(min(a,2)),
                       b*rng.randrange(-3,5)+rng.randrange(min(b,2))) for _ in range(15)})
            label=lambda x:(x[0]%a,x[1]%b)
            center=lambda x:(x[0]-x[0]%a,x[1]-x[1]%b)
            def Z(x,y):
                return ordinary(x,T(y))

            h=labeled_entropy((label(x),x) for x in A)
            f=labeled_entropy(((label(x),label(y)),Z(x,y)) for x in A for y in A)-h
            # Gamma intersection xi^{-1} Gamma has this exact diagonal basis.
            c=lcm(a,b)
            d=lcm(b,a//gcd(a,abs(v)))
            for m in range(3):
                # Columns of (T-mI) Delta in the standard rational basis.
                J,K=-m*c,v*d
                R,S=c,(u-m)*d
                det=abs(J*S-K*R)
                assert det%(a*b)==0
                idx=det//(a*b)
                assert idx==abs(m*m-u*m-v)*(c*d//(a*b))
                def U(x):
                    z,w=center(x)
                    return ((S*z-K*w)%det,(-R*z+J*w)%det)

                def both(x,y):
                    return tuple((i+m*j)%det for i,j in zip(U(x),U(y)))

                ref={}
                for x,y in product(A,repeat=2):
                    key=label(x),label(y),Z(x,y)
                    if key in ref:
                        collisions+=1
                    assert ref.setdefault(key,both(x,y))==both(x,y)
                hq=labeled_entropy((label(x),U(x)) for x in A)
                e=labeled_entropy(((label(x),label(y)),both(x,y)) for x in A for y in A)-hq
                hnew=labeled_entropy(((label(x),U(x)),x) for x in A)
                fnew=labeled_entropy(((label(x),label(y),U(x),U(y)),Z(x,y)) for x in A for y in A)-hnew
                assert hq<=log(idx)+EPS
                assert e>=-EPS and f-fnew>=e-EPS
                H=labeled_entropy(((label(x),label(y)),
                            tuple(w-m*z for w,z in zip(Z(x,y),y))) for x in A for y in A)
                assert hq<=H-h+EPS
                checks+=1
    return dict(quotient_and_index_checks=checks,colliding_inputs=collisions)


def J(t):
    return (t*t)//4


def row_partitions(z, maxpart):
    if not z:
        yield []
    else:
        for u in range(1,min(z,maxpart)+1):
            for p in row_partitions(z-u,u):
                yield [u]+p


def two_layers(rows,c,explicit):
    # Ordinary and shifted sums when the extra points are (x,0,1).
    a,b=rows[0],len(rows)
    assert c<=min(a,rows[-1])
    n0=sum(rows)
    ordinary0,shifted0=layer_sizes(rows)
    ordinary_size=ordinary0+n0+b*(c-1)+2*c-1
    shifted_size=shifted0+n0+a*(c-1)+c*c+c*rows[-1]
    # At output level (third,fourth) = (ell,0), x<c.
    for x in range(c):
        height=sum(x<r for r in rows)
        for ell in range(1,b):
            shifted_size+=max(0,rows[ell-1]-(height+rows[ell]-1))
    if explicit:
        pts={(x,y,0) for y,r in enumerate(rows) for x in range(r)}
        pts.update((x,0,1) for x in range(c))
        assert ordinary_size==card(pts,pts,False)
        assert shifted_size==card(pts,pts)
    return ordinary_size,shifted_size


def verify_gap():
    checked=explicit=clipped=targets=0
    savings=Counter()
    for t in range(24,101):
        for gap in range(1,6):
            n=J(t)+gap
            H=(t+1)*n-J(t+1)
            assert J(t)<n<=J(t+1)
            best=H
            for c in range(gap,6):
                for a in range(1,t):
                    b=t-a
                    z=a*b-n+c
                    if z<0:
                        continue
                    for deficits in row_partitions(z,a-1):
                        rows=[a]*(b-len(deficits))+[a-r for r in reversed(deficits)]
                        assert len(rows)==b and sum(rows)==n-c
                        brute=(t<=27 and (c==5 or not z))
                        e,f=two_layers(rows,c,brute)
                        explicit+=int(brute)
                        delta=b-a
                        lower=J(delta+1)+c*(gap-1+J(delta)-delta)
                        assert f-H>=lower
                        assert e>=5*n-3*c-2*t+b*(c-1)
                        if e<=5*n:
                            best=min(best,f)
                        if gap==1 and c==5 and delta==2-t%2 and len(deficits)<=1:
                            assert e==5*n-15+2*delta+z
                            assert f==H-3-t%2
                            targets+=1
                        checked+=1
            assert H-best==((3+t%2) if gap==1 else 0)
            savings[H-best]+=1
    # Balanced rectangles with a triangular corner cut.
    for s in range(10,91):
        a,b=s//2,(s+1)//2
        for n in range(J(s-1)+1,J(s)+1):
            r=J(s)-n
            h=0
            while (h+1)*(h+2)//2<=r:
                h+=1
            e=r-h*(h+1)//2
            rows=[min(a,s-1-h-y) for y in range(b)]
            for i in range(e):
                rows[b-i-1]-=1
            assert sum(rows)==n and rows[0]==a and rows[-1]>0
            o,u=layer_sizes(rows)
            assert u==s*n-J(s)<n*n
            assert 4*n-2*s+1<=o<=(2*a-1)*(2*b-1)-h*(2*h+1)
            assert o<=4*n
            clipped+=1
    return dict(near_rectangular_configurations=checked,explicit_sums=explicit,
                sharp_witnesses=targets,savings_in_reduced_problem=dict(savings),
                triangular_corner_cuts=clipped)


def convolution(f,g):
    # f[j] counts missing lattice points at height j, followed by zeros.
    a,b=len(f),len(g)
    x=f+[0]*(b+1)
    y=g+[0]*(a+1)
    return [min(x[i]+y[k-i] for i in range(max(0,k-b),min(a,k)+1))
            for k in range(a+b)]


def tri(h):
    return h*(h+1)//2


def expansions(z,m):
    if z==0:
        yield []
    else:
        h=1
        while h<=m and tri(h)<=z:
            for r in expansions(z-tri(h),h):
                yield [h]+r
            h+=1


def triangle_diagram(h):
    r=[]
    for value in reversed(h):
        points=[(i,j-i) for j in range(value) for i in range(j+1)]
        for j,c in enumerate(r):
            points.extend((i,value+j-i) for i in range(c))
        r=[0]*(1+max(y for _,y in points))
        for i,j in points:
            r[j]+=1
        assert r==sorted(r,reverse=True) and r[0]==value
    return r


def verify_corners():
    powers=pairtests=triples=direct=0
    diagrams={z:list(row_partitions(z,z)) for z in range(24)}
    h={z:list(expansions(z,z)) for z in diagrams}
    losses=[min(map(sum,h[z])) for z in diagrams]
    for z in diagrams:
        if z:
            assert losses[z]==min(j+losses[z-tri(j)] for j in range(1,z+1) if tri(j)<=z)
        v=max((sum(convolution(f,f)),f) for f in diagrams[z])[0]
        assert v==4*z-losses[z]
        for f in diagrams[z]:
            cur=f
            for m in (2,3,4):
                cur=convolution(cur,f)
                assert sum(cur)<=m*m*z-comb(m,2)*losses[z]
                powers+=1
            if z<=9:
                a=z+1
                pts={(i,j) for j,d in enumerate(f+[0]*(a-len(f)))
                     for i in range(d,a)}
                assert card(pts,pts,False)==(2*a-1)**2-sum(convolution(f,f))
                direct+=1
        for profiledata in h[z]:
            f=triangle_diagram(profiledata)
            assert sum(f)==z
            cur=f
            for m in (2,3,4):
                cur=convolution(cur,f)
                assert sum(cur)==sum(tri(m*t) for t in profiledata)
    for z,w in product(range(11),repeat=2):
        exact=max(sum(convolution(f,g)) for f in diagrams[z] for g in diagrams[w])
        witness=max((z+w+sum(a*b for a,b in zip(i,j)),i,j) for i in h[z] for j in h[w])
        f,g=map(triangle_diagram,witness[1:])
        assert sum(convolution(f,g))==exact==witness[0]
        pairtests+=1
    for z,w,r in product(range(6),repeat=3):
        exact=max(sum(convolution(convolution(f,g),u))
                  for f in diagrams[z] for g in diagrams[w] for u in diagrams[r])
        assert exact==max(z+w+r+sum(a*b for i,j in ((f,g),(g,u),(u,f))
                                    for a,b in zip(i,j))
                          for f in h[z] for g in h[w] for u in h[r])
        triples+=1
    return dict(number_of_partitions=sum(map(len,diagrams.values())),power_bounds=powers,
                direct_rectangle_enumerations=direct,mixed_pairs=pairtests,
                mixed_triples=triples,losses=losses)


def verify_transition():
    triples=paths=brute=0
    for x in range(1,81):
        for y in range(1,x+1):
            for z in range(1,y+1):
                lower=4*x*x+(x+y)**2+max(4*y*y,(x+z)**2)+(y+z)**2+4*z*z
                assert lower>=6*(x*x+y*y+z*z)+2*z*z
                triples+=1
    rng=Random(17669)
    for _ in range(2000):
        u,v=rng.randint(1,10),rng.randint(1,10)
        f=[rng.randint(1,25) for i in range(u)]
        g=[rng.randint(1,25) for i in range(v)]
        size=sum(max(f[j]+g[i-j]-1 for j in range(max(0,i-v+1),min(i,u-1)+1))
                 for i in range(u+v-1))
        assert u*v*size>=(u+v-1)*(v*sum(f)+u*sum(g)-u*v)
        paths+=1
    for a,b in product(range(1,6),repeat=2):
        for u,v in product(range(1,a+1),range(1,b+1)):
            pts={(i,j,0) for i,j in product(range(a),range(b))}
            pts.update((i,j,1) for i,j in product(range(u),range(v)))
            e=(2*a-1)*(2*b-1)+(a+u-1)*(b+v-1)+(2*u-1)*(2*v-1)
            f=a*b*(a+b-1)+a*v*(b+u-1)+u*(a+v-1)+u*(u+v-1)
            assert card(pts,pts,False)==e
            assert card(pts,pts)==f
            brute+=1
    phi=[]
    for i in range(201):
        theta=i/200
        if i<=100:
            y,value=0,1
        elif i==200:
            y,value=1,2**(-0.5)
        else:
            y=((3-theta)-sqrt((3-theta)**2-4*theta*(2*theta-1)))/(2*theta)
            assert 0<y<theta
            q=y*(theta-y)/(1-y*y)
            assert 0<q<.5 and abs((1-q)*y+q/y-theta)<EPS
            value=(1-q)*sqrt(1+y)
        for j in range(250):
            r=j/250
            assert value<=(1-theta*r)/((1-r)*sqrt(1+r))+EPS
        if i%20==0:
            phi.append((5+theta,round(2*value,9)))
    return dict(ranked_fiber_triples=triples,unequal_row_path_checks=paths,
                explicit_two_rectangle_sums=brute,leading_coefficient_samples=phi)


def verify_boundary():
    rng=Random(1401)
    pairs=steps=0
    for _ in range(1330):
        x=sorted([rng.randint(1,25) for i in range(rng.randint(1,30))],reverse=True)
        y=sorted([rng.randint(1,25) for i in range(rng.randint(1,25))],reverse=True)
        out=[0]*(len(x)+len(y)-1)
        for i,a in enumerate(x):
            for j,b in enumerate(y):
                out[i+j]+=a*b
        p=x[0]/sum(x)
        q=1-y[0]/sum(y)
        mi=entropy(out)-entropy(x)
        tail=fsum(a*log(sum(y[i:])/a) for i,a in enumerate(y))/sum(y)
        assert mi+EPS>=p*tail
        assert tail+EPS>=max(q/12,entropy(y)-eta(q)-q)
        pairs+=1
        # Half of the zero atom is marked. Check the conditional entropy cost.
        r=y[0]/sum(y)
        rem=[y[0]]+[2*a for a in y[1:]]
        assert (1-r/2)*entropy(rem)+EPS>=entropy(y)-hb(r/2)
        for s in (3,5,10,30,100,500):
            z=1/s
            v=z/(1-r/2)
            loss=(1-r/2)*((1-v)*p+v*max(rem)/sum(rem))
            ratio=(1-r/2)*v*max(rem)/sum(rem)/loss
            scaled=s*loss*hb(ratio)
            assert scaled<=2*r*(1+log(1+s*p/(2*r)))+EPS
            steps+=1
    # Independent numerical diagnostics for the dimension oscillation.
    def kap(m):
        return fsum(j*log(j) for j in range(1,m))-(m*m/2-m/2+1/12)*log(m)+m*m/4
    kappa=kap(1000)
    curves=[]
    for d in (8,12,16,24,32,48,64,96):
        assert abs(kap(d)-kappa)<0.01/(d*d)
        for a in (-.49,-.25,0,.25,.49):
            n=1<<int((d+a)**2/(2*LOG2))
            R=sqrt(2*log(n))
            dim=int(R+.5)
            b=box(n,dim)
            cnt=b[0]*b[-1]*prod(x+y-1 for x,y in zip(b,b[1:]))
            main=log(n)/dim+beta(dim)
            padded=b[0]*b[-1]*prod(x+y for x,y in zip(b,b[1:]))
            # Diagnostic constants on this specified finite grid only.
            assert -.0000001<(log(padded)-log(n)-main)*dim**2<12
            if d in (16,64,96):
                curves.append(dict(R=round(R,6),dimension=dim,
                                   scaled=round((log(cnt)-log(n)-R)*R+log(R)/6,8),
                                   prediction=round(.5*(dim-R)**2-2*kappa,8)))
    return dict(tail_information_laws=pairs,atom_split_checks=steps,
                kappa_at_1000=round(kappa,9),rounding_samples=curves)


def verify_prefixes():
    from itertools import permutations
    rng=Random(20270031)
    relations=paths=0
    tuples=[(6,10,-15),(8,4,-2,3),(18,-12,8,9,25),(2,3),
            (-16,8,4,2,1),(12,15,20,30),(1,-1,1,1,1),
            (30,42,70,105),(4,-6,15,9,-20,24)]
    # The moduli used by the counting step are the two quotients by the gcd.
    for aa in tuples:
        A=[{rng.randint(-9,10) for _ in range(rng.randint(1,6))} for _ in aa]
        for order in permutations(range(len(aa))):
            C=A[order[0]]
            g=abs(aa[order[0]])
            B={aa[order[0]]//g*x for x in C}
            lower=len(B)
            for j in order[1:]:
                a=aa[j]
                b=gcd(a,g)
                u,v=g//b,abs(a)//b
                R=len({x%u for x in A[j]})
                T=len({x%v for x in B})
                assert gcd(u,v)==1 and R<=u and T<=v
                prev=len(B)
                B={u*y+(a//b)*x for x in A[j] for y in B}
                assert len(B)>=R*prev+T*(len(A[j])-R)
                lower=lower*R+T*(len(A[j])-R)
                assert len(B)>=lower
                g=b
                relations+=1
            assert g==1
            paths+=1
    # Verify the expected total entropy deficit for a distinguished term
    # against all orders. Conditional label distributions need not be identical.
    count=0
    for aa in tuples:
        fibers=[Counter(rng.randint(-20,24) for _ in range(18)) for _ in range(3)]

        def defect(m):
            h=0
            for f in fibers:
                out=Counter()
                for x,w in f.items():
                    out[x%m]+=w
                h+=entropy(out.values())/len(fibers)
            return log(m)-h

        cost={d:defect(d) for a in aa for d in range(1,abs(a)+1) if not a%d}
        aggregate=[0.0]*len(aa)
        for order in permutations(range(len(aa))):
            g=abs(aa[order[0]])
            c=[0.0]*len(aa)
            for pos,j in enumerate(order[1:],1):
                a=aa[j]
                b=gcd(a,g)
                for x in order[:pos]:
                    c[x]+=cost[g//b]
                c[j]+=cost[abs(a)//b]
                g=b
            for j,x in enumerate(c):
                aggregate[j]+=x
        for a,value in zip(aa,aggregate):
            assert value/factorial(len(aa))<=2*cost[abs(a)]+EPS
            count+=1
    return dict(permutations=paths,successive_pair_counts=relations,
                expected_deficits_by_distinguished_term=count)


def verify_detection():
    from itertools import product
    import numpy as np
    rng=np.random.default_rng(989417)
    tests=nonzero=sdpi=0
    for coeff in [(2,-3),(1,8,-4),(6,10,15),(-4,6,9),(3,1,6,-4),
                  (1,-1,3,6),(3,5,6,-10),(2,2,3,3),(2,4,8,1)]:
        Q=abs(coeff[0]*coeff[1])
        for m in [1,2,3,4,5,6,10,12]:
            M=m*Q
            for rep in range(3):
                law=rng.random((2,M))
                law=law/law.sum(axis=1,keepdims=True)
                if rep<2:
                    law=(1+1.8*law*M)/(2.8*M)
                else:
                    law=.85/M+.15*law
                def H(arr):
                    a=arr[arr>1e-16]
                    return -float(a@np.log(a))
                h=.5*sum(H(x) for x in law)
                lo=.5*sum(H(x.reshape(m,Q).sum(axis=0)) for x in law)
                deficit=log(M)-h
                assert deficit<.125+EPS
                def muldist(a,p):
                    return np.bincount(a*np.arange(M)%M, weights=p, minlength=M)
                pre=[[np.fft.rfft(muldist(a,p)) for p in law] for a in coeff]
                out=0.
                for indices in product((0,1),repeat=len(coeff)):
                    zz=np.fft.irfft(np.prod([p[i] for p,i in zip(pre,indices)],axis=0),n=M)
                    out+=H(zz)/(2**len(coeff))
                high=log(m)-h+lo
                assert out-h+EPS>=(1-sqrt(2*max(0.,deficit)))*high
                assert out-h+EPS>=.5*high
                if high>1e-6:
                    nonzero+=1
                tests+=1
                for _ in range(2):
                    p=rng.random(M)**4
                    p/=p.sum()
                    q=rng.random(M)
                    q/=q.sum()
                    z=np.fft.irfft(np.fft.rfft(p)*np.fft.rfft(q),n=M)
                    assert log(M)-H(z)<=np.abs(q-1/M).sum()*(log(M)-H(p))+EPS
                    sdpi+=1
    return dict(surplus_steps=tests,positive_fine_deficits=nonzero,
                convolution_contractions=sdpi)


def verify_cyclic_layers():
    """Kneser's lower bound, and the exceptional-level coset count."""
    tests=short=large=exceptional=0
    for m in range(2,9):
        N=1<<m
        def translate(mask,t):
            return ((mask<<t)|(mask>>(m-t)))&(N-1)
        def support(a):
            return [j for j in range(m) if a>>j&1]
        tab=[[translate(a,t) for t in range(m)] for a in range(N)]
        idx=[support(a) for a in range(N)]
        sz=list(map(len,idx))
        per=[sum(1<<t for t in range(m) if tab[a][t]==a) for a in range(N)]
        def plus(a,b):
            c=0
            for j in idx[b]:
                c|=tab[a][j]
            return c
        for a in range(1,N):
            for b in range(1,N):
                z=plus(a,b)
                h=per[z]
                u,v=sz[plus(a,h)],sz[plus(b,h)]
                assert sz[z]>=u+v-sz[h]
                tests+=1
                if sz[z]<sz[a]+sz[b]:
                    short+=1
                    if sz[h]>1 and z<N-1:
                        large+=1
                for w in (4,9):
                    if sz[z]*w<(w-1)*(sz[a]+sz[b]):
                        assert w*sz[h]>sz[a]+sz[b]
                        assert max(u,v)<=sz[z]<w*sz[h]
                        assert sz[z]*2>=sz[a]+sz[b]
                        exceptional+=1
    return dict(kneser_pairs=tests,strict_shortfalls=short,
                proper_periods_of_size_above_one=large,
                exceptional_layers_for_two_weights=exceptional)


def weighted_convolution(U,V,m=0):
    W=Counter()
    for x,p in U.items():
        for y,q in V.items():
            W[(x+y)%m if m else x+y]+=p*q
    return W


def integer_sum_law(A,coeff):
    W=Counter({0:1})
    for a in coeff:
        W=weighted_convolution(W,Counter(a*x for x in A))
    return W


def residue_law(W,m):
    y=Counter()
    for x,z in W.items():
        y[x%m]+=z
    return y


def verify_surplus():
    from itertools import combinations
    sets=[{-16,-4,1,3,5,7,8,11,12,18},{2,5,11,17,29,38},
          {0,1,4,5,8,9},set(range(14)),{0,1,2,9,10,11,19,21}]
    cases=[(6,10,-15),(6,10,15,30),(6,12,18,-35),
           (-9,3,6,14),(6,12,17),(4,5,6),(3,11,20),(7,-6),(1,2,4)]
    aux=loss=loss_positive=detect=pos=0
    for A,coeff in product(sets,cases):
        X=Counter(A)
        Z=integer_sum_law(A,coeff)
        H=abs(coeff[-1])
        c=gcd(*coeff[:-1])
        assert gcd(H,c)==1
        def Hr(W,m):
            return entropy(residue_law(W,m).values())
        def h(r,m):
            return Hr(X,r*m)-Hr(X,r)
        def delta(r):
            return Hr(Z,r)-Hr(X,r)
        for r in (1,2,3,5):
            for u in (1,2,3,4,5,6,8,10,15):
                for b in (H,c):
                    if gcd(b,u)==1:
                        cost=h(r,b)-h(r*u,b)
                        assert -EPS<=cost<=delta(r*b*u)-delta(r)+EPS
                        loss+=1
                        loss_positive+=cost>EPS
                for size in range(1,len(coeff)+1):
                    for sub in combinations(coeff,size):
                        Y=integer_sum_law(A,sub)
                        assert Hr(X,r)<=Hr(Y,r)+log(H)+EPS
                        assert delta(r*u)-delta(r)+EPS>=Hr(Y,r*u)-Hr(Y,r)-h(r,u)
                        aux+=1
                if u>1:
                    p=next((t for t in [2,3,5] if u%t==0),None)
                    if p is None:
                        continue
                    def vp(z):
                        s=0
                        while z%p==0:
                            z//=p
                            s+=1
                        return s
                    v=sorted(map(vp,coeff))[1]
                    if v>vp(u):
                        continue
                    x=log(p)-h(r*u,p)
                    if (v and log(u)-h(r,u)<.125) or (not v and x<.125):
                        assert delta(r*u*p)-delta(r*u)+EPS>=x/2
                        detect+=1
                        pos+=x>EPS
    assert loss_positive and pos
    return dict(auxiliary_surpluses=aux,coprime_comparisons=loss,
                positive_coprime_information=loss_positive,
                one_digit_detections=detect,positive_digit_deficits=pos)


def verify_digit_paths():
    """Check both readings by conditioning exactly on the integer residues."""
    sets=[{-16,-4,1,3,5,7,8,11,12,18}, {2,5,11,17,29,38},
          {0,1,4,5,8,9}, set(range(12)), {0,1,2,9,10,11,19,21}]
    cases=[(6,10,-15),(6,10,15,30), (6,12,18,-35),
           (-9,3,6,14),(6,12,17),(4,5,6),(3,11,20),(7,-6),(1,2,4)]
    paths=steps=full=partial=coupled_bounds=losses=0
    for A,coeff in product(sets,cases):
        X=Counter(A)
        Z=integer_sum_law(A,coeff)
        G=log(len(Z)/len(A))
        E=log(len(weighted_convolution(X,X))/len(A))
        H=abs(coeff[-1])
        c=gcd(*coeff[:-1])
        def Hr(W,m):
            return entropy(residue_law(W,m).values())
        def group(A,factor,divisor,m,extra=1):
            # The carry is fixed within each fiber and does not affect entropy.
            ret=defaultdict(Counter)
            for z in A:
                ret[z%(divisor*extra)][(factor*(z//divisor))%m]+=1
            return [(w,sum(w.values())/len(A)) for w in ret.values()]
        def make_sum(laws,m):
            out=[(Counter({0:1}),1.)]
            for law in laws:
                tmp=defaultdict(float)
                for (u,p),(v,q) in product(out,law):
                    w=weighted_convolution(u,v,m)
                    key=tuple(sorted((a,Fraction(b,sum(w.values()))) for a,b in w.items()))
                    tmp[key]+=p*q
                out=[(dict(w),p) for w,p in tmp.items()]
            return out
        def ha(laws,r):
            return fsum(p*entropy(residue_law(l,r).values()) for l,p in laws)
        def ad(l1,l2,r):
            return fsum(p*q*entropy(weighted_convolution(a,b,r).values())
                        for (a,p),(b,q) in product(l1,l2))
        for r,case in product([1,2,5],[1,2]):
            m=H if case==1 else c
            if m==1:
                continue
            co1,co2=(coeff[:-1],coeff[-1:]) if case==1 else (coeff[-1:],coeff[:-1])
            assert all(v%m==0 for v in co2)
            co2=tuple(v//m for v in co2)
            def h(u):
                return Hr(X,r*u)-Hr(X,r)
            def loss(u):
                return h(H)+h(u)-h(u*H) if case==2 else 0.
            cap=G-Hr(Z,r)+Hr(X,r)-(h(H) if case==2 else 0)
            for middle in {2,m,m//2,3}:
                if middle<2 or m%middle:
                    continue
                paths+=1
                t=1
                D=sg=se=sl=sd=0.
                for i,s in enumerate([m,middle,m,middle,m],1):
                    prev=t
                    t*=s
                    u=h(t)-h(prev)
                    v=h(t//m)-(h(prev//m) if i>1 else 0.)
                    lam=loss(t//m)-(loss(prev//m) if i>1 else 0.)
                    assert lam>=-EPS
                    P=make_sum([group(A,vv,prev*r,s) for vv in co1],s)
                    Q=make_sum([group(A,vv,prev//m*r,s,H if case==2 else 1)
                               for vv in co2] if i>1 else [],s)
                    hp,hq=ha(P,s),ha(Q,s)
                    for ss in range(1,s+1):
                        if s%ss==0:
                            assert ha(P,ss)+EPS>=h(prev*ss)-h(prev)
                    assert hp+EPS>=u and hq+EPS>=v-lam
                    j=ad(P,Q,s)
                    g=j-u
                    a=j-.5*(u+v)+lam
                    z=h(t)-h(t//m)
                    assert abs(D+u-v-z)<EPS
                    assert g>=-EPS and a+EPS>=.5*abs(z-D)
                    assert a+EPS>=j-.5*(hp+hq) and hp<=u+2*a+EPS
                    if s==m:
                        assert abs(z-u)<EPS
                        full+=1
                    else:
                        partial+=1
                    D=z
                    sg+=g
                    sd+=a
                    sl+=lam
                    steps+=1
                    losses+=lam>EPS
                    qx=group(A,1,prev*r,s)
                    se+=ad(qx,qx,s)-u
                    assert se<=E+EPS
                    assert abs(sd-sg-.5*D-sl)<EPS
                    assert abs(sl-loss(t//m))<EPS
                    assert sg+(D if case==1 else 0.)<=cap+EPS
                    for w in (0.,.1,.5,.9,1.):
                        assert j+EPS>=(1-w)*u+w*v-lam
                        coupled_bounds+=1
    assert losses and partial
    return dict(paths=paths,steps=steps,whole_factors=full,
                strict_divisor_factors=partial,
                conditional_weight_tests=coupled_bounds,positive_extra_losses=losses)


def run():
    if not __debug__:
        raise RuntimeError("Do not run with assertions disabled.")
    answers={}
    for title,task in [('finite',verify_finite),('boxes',verify_boxes),
                       ('layers',verify_layers),('mesh',verify_mesh),
                       ('coupling',verify_couplings),('several',verify_several),
                       ('arrays',verify_shape_formulas),('transport',verify_transport),
                       ('subspaces',verify_common_space),('integer',verify_integer_coefficients),
                       ('algebraic',verify_algebraic),('gap',verify_gap),
                       ('corners',verify_corners),('transition',verify_transition),
                       ('boundary',verify_boundary),('prefixes',verify_prefixes),
                       ('detection',verify_detection),('cyclic',verify_cyclic_layers),
                       ('surplus',verify_surplus),('digits',verify_digit_paths)]:
        answers[title]=task()
        print("PASS",title, flush=True)
    if '--save' in sys.argv:
        destination=Path(__file__).with_name('verification.json')
        destination.write_text(json.dumps(answers,ensure_ascii=False,indent=2)+"\n",encoding='utf8')
    print(json.dumps(answers, separators=(',',':')))


if __name__ == '__main__':
    run()
