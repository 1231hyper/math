"""Exact independent examples for diagonal_simplices.tex and its translation.

Only Python 3.9+ standard library. For the exhaustive proof on the torus
see verify_kollar.py and replay_kollar.cpp. No geometric theorem is verified
by the finite checks in this file.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import comb, factorial, prod
from pathlib import Path
from random import Random
import json


def compositions(n, d):
    if d == 1:
        yield (n,)
    else:
        for t in range(n+1):
            for rest in compositions(n-t, d-1):
                yield (t,)+rest


def T(d):
    return comb(2*d-1, d)


def tau(d):
    return sum(comb(d, 2*i)*comb(2*i, i) for i in range(d//2+1))


def B(d, t):
    return prod(t+j for j in range(d))/factorial(d) if isinstance(t, Q) else comb(t+d-1, d)


def count(weights, t):
    # Exact knapsack by weighted degree. There is no decomposition into
    # slant-height columns in this computation.
    limit = Q(t)*sum(weights)/len(weights)
    m = int(limit)
    rows = [1]+[0]*m
    for w in weights:
        for j in range(w, m+1):
            rows[j] += rows[j-w]
    return sum(rows) - (rows[m] if limit == m else 0), sum(rows)


def small_weights():
    cases = 0
    tested = Counter()
    for d in range(1, 9):
        for w in combinations_with_replacement(range(1, 6), d):
            for t in {Q(1, 3), Q(1), Q(3, 2), Q(2), Q(3), Q(d), Q(2*d), Q(3*d+1, 3)}:
                op, cl = count(w, t)
                m = int(t)
                chord = B(d, m)+(t-m)*comb(m+d-1, d-1)
                assert op >= chord >= B(d, t)
                assert cl > chord
                if t == m:
                    assert (op == chord) == (w[0] == w[-1])
                if t == d:
                    assert cl >= T(d)+max(Q(tau(d)+1, 2), Q(T(d), 64))
                    tested[d] += 1
                cases += 1
    for m in range(1, 201):
        assert count((2*m+2, 2*m+3), 2*m)[1] == 2*m*m+2*m+1
    return dict(cases=cases, diagonal_cases=dict(tested), planar_equalities=200)


def perturbation():
    # Verify the upper-bound example without enumerating enormous integer
    # knapsack tables: certify the degrees using endpoints, then test every
    # composition on the ONLY ambiguous layer.
    samples = []
    for d in range(1, 11):
        b = 2*d+3
        weights = [b**d-b**(d-1-i) for i in range(d)]
        total = sum(weights)
        assert max(weights)*(d-1) < total < min(weights)*(d+1)
        boundary = 0
        for r in compositions(d, d):
            lower = sum(x*y for x, y in zip(r, weights)) <= total
            assert lower == (next((x for x in r if x != 1), 2) > 1)
            boundary += lower
        assert boundary == 1 + sum(T(i) for i in range(1, d))
        samples.append(dict(d=d, boundary=boundary, full=T(d)+boundary))
    return samples


def projection_residues():
    rng = Random(271828)
    checks = cols = 0
    for d in range(1, 8):
        for _ in range(14):
            a = sorted(rng.randint(3, 24) for _ in range(d))
            n = d
            t = T(n)
            delta = res = 0
            for v in compositions(n, d):
                z = sum((x-1)*w for w, x in zip(a, v))
                h = v[0]*a[0]-z
                col = a[0]*max(0, 1+h//a[0])-h
                r = a[0]-((-z) % a[0])
                assert col >= r > 0
                if not v[0]:
                    assert col >= max(0, z)
                assert Q(r, a[0]) >= int(z <= 0)+Q(z, a[0])-max(Q(z, a[0]), 0)**4
                delta += col
                res += r
                cols += 1
            assert res % a[0] == delta % a[0] == 0
            assert res//a[0] >= (tau(d)+1)//2
            assert d*res >= a[0]*t
            assert 64*delta >= a[0]*t
            assert count(a, d)[1] >= t+delta//a[0]
            checks += 1
    return dict(weights=checks, verified_columns=cols)


def moment_test():
    samples = 0
    points = 0
    rng = Random(314159)
    for q in range(1, 10):
        for n in (q, q+1):
            f = [Q(1)]
            for j in range(4):
                f.append(f[-1]*Q(n-j, q+j))
            for _ in range(6):
                a = [rng.randint(-15, 15) for _ in range(q)]
                c = [x*q-sum(a) for x in a]
                p2, p4 = sum(x*x for x in c), sum(x**4 for x in c)
                M2 = (f[1]+f[2])*p2
                M4 = (f[1]+7*f[2]+12*f[3]+6*f[4])*p4 + 3*(f[2]+2*f[3]+f[4])*p2**2
                m1 = m2 = m4 = mp = neg = count_y = 0
                for r in compositions(n, q):
                    y = sum(x*t for x, t in zip(c, r))
                    m1 += y
                    m2 += y*y
                    m4 += y**4
                    mp += max(y, 0)
                    neg += y <= 0
                    count_y += 1
                assert count_y == comb(n+q-1, q-1)
                assert m1 == 0 and M2*count_y == m2 and M4*count_y == m4
                assert M4 <= 10*M2**2
                assert 40*mp*mp >= m2*count_y
                assert (10*neg+3*count_y)**2 >= 12*count_y**2
                samples += 1
                points += count_y
    assert (Q(1, 64)+10*Q(11, 50)**4+Q(3, 10))**2 < Q(12, 100)
    assert Q(7*11*64, 15*50)**2 > 42
    return dict(samples=samples, points=points)


def root_sign(p, q):
    lhs = (p+q)**(p+q)
    rhs = 4**(p-q)*(p-q)**(p-q)*q**(2*q)
    return (lhs > rhs)-(lhs < rhs)


def root_bounds(c):
    # Directed rational bounds for the logarithms, with the geometric tail.
    def log_interval(x):
        z = Q(x-1, x+1)
        assert 0 < z < 1
        s = 2*sum(z**(2*j+1)/(2*j+1) for j in range(55))
        return s, s+2*z**111/(111*(1-z*z))
    a, b, h = [log_interval(x) for x in (c+1, c-1, Q(4))]
    return ((c+1)*a[0]-(c-1)*(b[1]+h[1]),
            (c+1)*a[1]-(c-1)*(b[0]+h[0]))


def section_test():
    # g is strictly decreasing throughout [9/2,5].
    assert root_sign(9, 2) > 0 and root_sign(5, 1) < 0
    assert root_sign(581, 125) > 0 and root_sign(46481, 10000) < 0
    assert root_bounds(Q(4648025, 1000000))[0] > 0
    assert root_bounds(Q(4648026, 1000000))[1] < 0
    assert Q(11, 7)**2*Q(6, 11)**2*Q(18, 16)*Q(30, 29)**2 < 1
    # For fixed r, the quotient ambient/T is decreasing in n >= 4r.
    # Check its first admissible n for each r by exact binomial comparisons.
    rows = []
    for r in range(1, 501):
        n = (46481*r + 9999)//10000
        while root_sign(n-1, r) < 0:
            n -= 1
        assert root_sign(n, r) <= 0
        assert comb(n+r+1, 2*r) < T(n-2*r+1)
        if r <= 15:
            t = 4*r
            while comb(t+r+1, 2*r) >= T(t-2*r+1):
                t += 1
            rows.append((r, n, t))
    assert (T(6), tau(6)) == (462, 141)
    assert comb(12, 4) == 495 < T(6)+(tau(6)+1)//2 == 533
    assert 495-comb(9, 4) == 369 < T(6)
    return dict(direct_comparisons=500, root_open_interval=['4.648025', '4.648026'],
                codim_dimension_ambient_threshold=rows,
                exceptional_case={'n': 9, 'r': 2, 'h4_upper': 495, 'h3_upper': 369})


def integral_layers():
    # Integral diagonal points s*1, with checks of the same estimates using
    # the total-degree boundary and the independent knapsack computation.
    rng = Random(91430)
    total = boundary_points = ternary = 0
    for d, limit in ((1,24), (2,20), (3,18), (4,7), (5,4), (6,2)):
        for s in range(1, limit+1):
            m = d*s
            T0 = B(d,m)
            expected = 1+sum(B(j,j*s) for j in range(1,d+1))
            assert T0 == comb(m+d,d)*s//(s+1) and T0%s == 0
            assert T0 // s == comb(m+d-1,d-1)
            if d>1:
                assert (s+1)*B(d-1,(d-1)*s) <= T0
            b = 4*m+2
            a = tuple(b**d-b**(d-1-i) for i in range(d))
            assert max(a)*(m-1) < s*sum(a) < min(a)*(m+1)
            n = 0
            for x in compositions(m,d):
                lower = sum(u*v for u,v in zip(a,x)) <= s*sum(a)
                assert lower == (next((t for t in x if t!=s),s+1)>s)
                n += lower
                boundary_points += 1
            assert T0+n == expected
            for _ in range(13):
                weights = sorted(rng.randint(1,11) for _ in range(d))
                op,cl=count(weights,m)
                assert op>=T0 and cl>T0
                if d<=3:
                    assert cl>=expected
                    ternary+=1
                total+=1
    return dict(knapsacks=total, extremal_bounds_dim_at_most_three=ternary,
                sloping_face_points=boundary_points)


def lower_riesz():
    # Compute both quantities by dynamic programming, without rounding.
    def right(w,t):
        n=len(w)
        c=[1]
        for j in range(n+1):
            c=[0]+c
            for i in range(len(c)-1):
                c[i]+=j*c[i+1]
        elem=[Q(1)]+[Q(0)]*n
        for x in w:
            for i in range(n-1,-1,-1):
                elem[i+1]+=elem[i]/x
        return sum(elem[j]*t**(j+1)*c[j+1]/comb(n,j) for j in range(n+1))/factorial(n+1)
    checks=equality=0
    for d in range(1,7):
        for w in combinations_with_replacement(range(1,5),d):
            for t in range(1,15):
                coeff=[1]+[0]*(t-1)
                for x in w:
                    for i in range(x,t):
                        coeff[i]+=coeff[i-x]
                value=sum((t-i)*c for i,c in enumerate(coeff))
                bound=right(w,t)
                assert value>=bound
                checks+=1
                if w[0]==w[-1] and t%w[0]==0:
                    assert value==bound
                    equality+=1
    return dict(riesz_sums=checks, equal_weight_integer_tests=equality)


def head_tail():
    # Check the conditional threshold shift (including ties) and the
    # exact number of completions for fixed exceptional coordinates.
    rng=Random(707933)
    tests=ties=checks=0
    for d in range(2,8):
        for s in (1,2,3):
            for r in (1,min(2,d-1)):
                for _ in range(8):
                    a=[rng.randint(1,9) for _ in range(r)]
                    b=rng.randint(2,8)
                    full=a+[b]*(d-r)
                    lim=s*sum(full)
                    ans=0
                    for m in range(lim//min(a)+1):
                        for x in compositions(m,r):
                            z=sum(w*(u-s) for w,u in zip(a,x))-b*(m-r*s)
                            degree=d*s-m+((-z)//b)
                            assert degree == (lim-sum(u*w for u,w in zip(x,a)))//b
                            if degree>=0:
                                ans+=comb(degree+d-r,d-r)
                            tests+=1
                            ties+=z%b==0
                    assert ans==count(full,d*s)[1]
                    checks+=1
    return dict(per_head_comparisons=tests, integral_shifts=ties,
                counts_with_repeated_final_weight=checks)


def conditional_moments():
    rng=Random(57721)
    count0=0
    for d in range(2,8):
        for s in (1,2,3):
            for j in (-2,-1,0,1,2):
                l=d*s+j
                # The shape of the profile includes a constant drift when
                # the head is conditioned and its complement recentered.
                a=[rng.randint(-9,9) for _ in range(d)]
                c=[d*v-sum(a) for v in a]
                moment=sum(l*(l+d)*x*x for x in c)
                mult=comb(d+l-1,d-1)
                assert moment*mult%(d*(d+1))==0
                if mult<=50000:
                    m2=sum(sum(x*y for x,y in zip(c,v))**2 for v in compositions(l,d))
                    assert d*(d+1)*m2==mult*moment
                for h in range(min(l+1,7)):
                    W=comb(l-h+d-2,d-2)
                    assert Q(W,mult)==Q(d-1,d+l-1-h)*prod(
                        Q(l-i,d+l-1-i) for i in range(h))
                    count0+=1
    return dict(offset_marginals=count0, layer_variances_and_integrality=90)


def main():
    if not __debug__:
        raise RuntimeError('Run without -O.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--save', action='store_true')
    args = parser.parse_args()
    data = {}
    for fn in [small_weights, perturbation, projection_residues, moment_test, section_test,
               integral_layers, lower_riesz, head_tail, conditional_moments]:
        data[fn.__name__] = fn()
        print('PASS', fn.__name__, flush=True)
    out = json.dumps(data, indent=2, sort_keys=True)+'\n'
    if args.save:
        Path(__file__).with_name('verification_simplices.json').write_text(out, encoding='utf-8')
    print(out, end='')


if __name__ == '__main__':
    main()
