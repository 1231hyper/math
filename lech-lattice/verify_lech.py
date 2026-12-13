"""Exact finite consistency tests for lech_lattice(.tex / _zh.tex).

Only the Python 3.9+ standard library is used. No floating-point comparisons.
Run with python -I -B verify_lech.py --save to refresh verification_lech.json.
The checks concern examples and algebraic identities, not the general proofs.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import reduce
from itertools import combinations, permutations, product
from math import ceil, comb, factorial as fac, gcd, lcm, prod
from pathlib import Path
from random import Random
import json


def coeffs(n):
    c = [[1]]
    for d in range(1, n + 1):
        old = c[-1]
        c.append([(d - 1) * i + j for i, j in zip(old + [0], [0] + old)])
    return c


C = coeffs(40)


def rounding():
    # Integrate the fractional parts v and the initial offset simultaneously.
    # The j+1 consecutive residues modulo 1 are independent uniforms. A bit
    # is one precisely at a descent. Conditional on k descents, permuting the
    # coordinate names gives a uniform k-subset of the j positions.
    euler = [1]
    descents = []
    for j in range(40):
        if j:
            euler = [(k + 1) * a + (j + 1 - k) * b
                     for k, (a, b) in enumerate(zip(euler + [0], [0] + euler))]
        assert sum(euler) == fac(j + 1)
        if j <= 8:
            direct = Counter(sum(x > y for x, y in zip(p, p[1:]))
                             for p in permutations(range(j + 1)))
            assert euler == [direct[k] for k in range(j + 1)]
        descents.append(euler)
    # A lattice point with i positive coordinates belongs to
    # (j choose i)/(m choose i) of the j-faces as a proportion, and all k
    # descents must occur among those i positions.
    omega = [[sum(Q(a * comb(i, k), fac(j + 1) * comb(j, k))
                  for k, a in enumerate(descents[j]) if k <= i)
              for i in range(j + 1)] for j in range(40)]
    tested = 0
    shifted = 0
    for m in range(40):
        b = [Q(C[m + 1][j + 1] * fac(j + 1), fac(m + 1))
             for j in range(m + 1)]
        assert min(b) > 0
        for i in range(m + 1):
            coefficient = sum(b[j] * Q(comb(j, i), comb(m, i)) * omega[j][i]
                              for j in range(i, m + 1))
            assert coefficient == 1, (m, i, coefficient)
            tested += 1
            assert sum(C[m][j] * comb(j, i) for j in range(i, m + 1)) == C[m + 1][i + 1]
            shifted += 1
    return {"dimensions_m": [0, 39], "permutations": sum(fac(j) for j in range(1, 10)),
            "support_coefficients": tested, "generator_coefficients": shifted}


def check_faces(w, generators, count, equality):
    # w[F] is the normalized volume on each nonempty coordinate face.
    d = len(generators[0])
    full = (1 << d) - 1
    assert set(w) == set(range(1, full + 1))
    groups = [[] for _ in range(d + 1)]
    for face, volume in w.items():
        assert volume > 0
        axes = [i for i in range(d) if face >> i & 1]
        j = len(axes)
        groups[j].append(volume)
        if j >= 2:
            areas = [w[face ^ (1 << i)] for i in axes]
            assert prod(areas) >= volume ** (j - 1)
            for u in generators:
                if all(not x or (face >> i & 1) for i, x in enumerate(u)):
                    assert sum(u[i] * t for i, t in zip(axes, areas)) >= volume
    means = [Q(0)] + [sum(row, Q(0)) / len(row) for row in groups[1:]]
    rhs = sum(C[d][j] * means[j] for j in range(1, d + 1))
    assert fac(d) * count >= rhs
    all_equal = True
    for j in range(1, d + 1):
        assert means[j] ** d >= w[full] ** j
        if means[j] ** d > w[full] ** j:
            all_equal = False
    assert (all_equal and fac(d) * count == rhs) == equality
    for i in range(d):
        directional = sum(Q(C[d][j], comb(d - 1, j - 1)) *
                          sum(v for mask, v in w.items()
                              if mask >> i & 1 and bin(mask).count("1") == j)
                          for j in range(1, d + 1))
        assert directional <= fac(d) * count
    return len(w)


def axes(a):
    return [tuple(x if i == j else 0 for j in range(len(a))) for i, x in enumerate(a)]


def dent(a, u=None):
    # Intersection of half-spaces for the upper hull of the axis intercepts
    # and, optionally, one point under the facet. Interior faces are cones
    # from this extra point to the opposite ridges of the original simplex.
    d = len(a)
    gens = axes(a)
    forms = []
    mask = (1 << d)
    v = 1
    if u is not None:
        gens.append(u)
        mask = sum(1 << i for i, t in enumerate(u) if t)
        v = sum(t / x for t, x in zip(u, a))
        assert 0 < v < 1
    for i in range(d):
        if u is not None and not u[i]:
            continue
        form = [1 / x for x in a]
        if u is not None:
            form[i] += (1 - v) / u[i]
        scale = lcm(*(x.denominator for x in form))
        forms.append((tuple(int(x * scale) for x in form), scale))
        if u is None:
            break
    w = {}
    for face in range(1, 1 << d):
        w[face] = prod(x for j, x in enumerate(a) if face >> j & 1) * (
            v if (mask & face) == mask else 1)
    # Slice by the last coordinate, using exact strict inequalities.
    count = 0
    for z in product(*(range(ceil(x)) for x in a[:-1])):
        top = max((t - sum(b * s for b, s in zip(f, z)) + f[-1] - 1) // f[-1]
                  for f, t in forms)
        count += max(0, top)
    intercepts = [w[1 << j] for j in range(d)]
    eq = (u is None or bin(mask).count("1") == 1) and len(set(intercepts)) == 1
    eq = eq and intercepts[0].denominator == 1
    return check_faces(w, gens, count, eq), eq


def rational_tests():
    rng = Random(30107)
    cases = Counter()
    faces = equalities = 0
    for d in range(1, 9):
        for t in (Q(1), Q(2), Q(3), Q(5, 2), Q(2, 3)):
            n, eq = dent([t] * d)
            cases[d] += 1
            faces += n
            equalities += eq
        for _ in range(72 if d <= 5 else 18):
            a = [Q(rng.randint(1, 14 if d <= 5 else 6), rng.randint(1, 5))
                 for _ in range(d)]
            n, eq = dent(a)
            cases[d] += 1
            faces += n
            equalities += eq
            p = [rng.randrange(5) for _ in range(d)]
            p[rng.randrange(d)] += 1
            denom = sum(p) + rng.randint(1, 7)
            u = [x * k / denom for k, x in zip(p, a)]
            n, eq = dent(a, u)
            cases[d] += 1
            faces += n
            equalities += eq
    return {"dimensions": dict(cases), "upper_sets": sum(cases.values()),
            "nonempty_faces": faces, "equality": equalities}


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def cross(a, b):
    return tuple(a[i - 2] * b[i - 1] - a[i - 1] * b[i - 2] for i in range(3))


def det(u, v):
    return u[0] * v[1] - u[1] * v[0]


def chain(points):
    lower = []
    for p in sorted(set(points)):
        while len(lower) >= 2 and det(sub(lower[-1], lower[-2]), sub(p, lower[-1])) <= 0:
            lower.pop()
        lower.append(p)
    return lower


def volume_2(gens):
    # Keep only edges with negative slope on the lower boundary.
    hull = chain(gens)
    return sum(-det(a, b) for a, b in zip(hull, hull[1:]) if a[1] > b[1])


def facets_3(gens):
    # All visible facets have strictly positive inward normal. A supporting
    # plane is stored just once even if it has more than three generators.
    planes = {}
    for x, y, z in combinations(gens, 3):
        normal = cross(sub(y, x), sub(z, x))
        if max(normal) < 0:
            normal = tuple(-t for t in normal)
        if min(normal) <= 0:
            continue
        common = reduce(gcd, normal)
        normal = tuple(t // common for t in normal)
        height = dot(normal, x)
        if any(dot(normal, p) < height for p in gens):
            continue
        if normal not in planes:
            points = {u[:2]: u for u in gens if dot(normal, u) == height}
            upper = chain([(-i, -j) for i, j in points])
            poly = (chain(points)[:-1] + [(-i, -j) for i, j in upper[:-1]])
            poly = [points[p] for p in poly]
            assert len(set(poly)) == len(poly) >= 3
            volume = sum(abs(dot(poly[0], cross(v, w)))
                         for v, w in zip(poly[1:-1], poly[2:]))
            assert volume > 0
            planes[normal] = (height, volume, len(poly))
    assert planes
    return planes


def polyhedra():
    # Arbitrary small 3D monomial ideals. Compare their colength to the
    # strict lattice count, evaluating the latter from all supporting planes.
    rng = Random(10341)
    num_planes = 0
    nonsimplicial = 0
    holes = 0
    examples = 0
    for i in range(480):
        a = [rng.randint(2, 9) for _ in range(3)]
        gens = set(axes(a))
        for _ in range(rng.randint(2, 14)):
            x = tuple(rng.randrange(t) for t in a)
            if sum(x):
                gens.add(x)
        gens = sorted(gens)
        facets = facets_3(gens)
        num_planes += len(facets)
        nonsimplicial += sum(k > 3 for h, v, k in facets.values())
        w = {7: sum(v for h, v, k in facets.values())}
        for j in range(3):
            w[1 << j] = min(sum(z) for z in gens if sum(z) == z[j])
            w[7 - (1 << j)] = volume_2([z[:j] + z[j+1:] for z in gens if not z[j]])
        count = 0
        length = 0
        for z in product(*map(range, a)):
            outside = any(dot(n, z) < h for n, (h, v, k) in facets.items())
            missing = not contains(gens, z)
            assert not outside or missing
            count += outside
            length += missing
        eq = len(facets) == 1 and (1, 1, 1) in facets
        check_faces(w, gens, count, eq)
        holes += length > count
        # Check the first term of the stability estimate without radicals:
        # prod(w_i) >= W^2 and a max(w_i) >= W.
        order = min(map(sum, gens))
        assert order ** 3 <= w[7] <= order * max(w[3], w[5], w[6])
        examples += 1
    return {"examples": examples, "visible_facets": num_planes,
            "nonsimplicial": nonsimplicial, "strict_colength_gap": holes}


def contains(gens, x):
    return any(all(a <= b for a, b in zip(p, x)) for p in gens)


def minimize(gens):
    answer = []
    for z in sorted(set(gens), key=lambda p: (sum(p), p)):
        if not contains(answer, z):
            answer.append(z)
    return answer


def power(gens, q):
    total = [tuple(0 for x in gens[0])]
    for _ in range(q):
        total = minimize(tuple(u + v for u, v in zip(x, y)) for x in total for y in gens)
    return total


def pieces(v, b):
    m = 1 + max((max(t) for t in v), default=0)
    for u in product(range(m + 1), repeat=b):
        if not contains(v, u):
            yield u, tuple(i for i in range(b) if u[i] == m)


def restrict(u, face):
    return minimize(tuple(t[j] for j in face)
                    for t in u if all(not x or i in face for i, x in enumerate(t)))


def hilbert(u, v, a):
    result = Counter()
    for x in product(*map(range, a)):
        if not contains(v, x) and not contains(u, x):
            result[sum(x)] += 1
    return result


def monomial_rings():
    # k[[x,y,z]]/J of dimension 1 or 2. Choose exponent sets V for J,
    # U for the preimage of an ideal. Compute lengths directly. Check that
    # the q-th power lengths satisfy the sum over all retained pieces.
    rng = Random(101)
    count = trials = deficient = proper = copies = 0
    top = Counter()
    for _ in range(64):
        v = minimize(z for z in (tuple(rng.randrange(3) for j in range(3))
                                  for _ in range(rng.randint(1, 4))) if sum(z) > 0)
        if not v:
            continue
        blocks = list(pieces(v, 3))
        d = max(len(f) for u, f in blocks)
        if d == 0:
            continue
        assert d in (1, 2)
        top[d] += 1
        leading = [f for _, f in blocks if len(f) == d]
        # Direct evaluation of the d-th finite difference at large q.
        q0 = 11
        values = [sum(not contains(v, (i, j, k)) for i in range(q) for j in range(q-i)
                      for k in range(q-i-j)) for q in range(q0, q0 + d + 1)]
        e = sum((-1) ** (d - i) * comb(d, i) * v0 for i, v0 in enumerate(values))
        assert len(leading) == e
        copies += len(leading)
        a = tuple(rng.randint(2, 4) for j in range(3))
        u = minimize(v + axes(a) + [z for z in (tuple(rng.randrange(t) for t in a)
                                                 for _ in range(4)) if sum(z)])
        h = hilbert(u, [], a)
        cap = sum(min(n, comb(j + d - 1, d - 1)) for j, n in h.items())
        deficient += cap < sum(h.values())
        for f in set(leading):
            uf = restrict(u, f)
            h0 = hilbert(uf, [], tuple(a[j] for j in f))
            assert all(t <= min(h[j], comb(j + d - 1, d - 1)) for j, t in h0.items())
            volume = min(z[0] for z in uf) if d == 1 else volume_2(uf)
            assert cap >= volume if d == 1 else 2 * cap - volume >= 0 and (
                2 * cap - volume) ** 2 >= volume
        for q in (1, 2, 3, 4):
            uq = power(u, q)
            lhs = sum(hilbert(uq, v, tuple(t * q for t in a)).values())
            costs = {(): 1}
            for f in {f for _, f in blocks if f}:
                uf = restrict(u, f)
                assert power(uf, q) == restrict(uq, f)
                costs[f] = sum(hilbert(power(uf, q), [],
                                       tuple(a[j] * q for j in f)).values())
            rhs = sum(costs[f] for _, f in blocks)
            assert lhs <= rhs
            proper += lhs < rhs
            trials += 1
        count += 1
    return {"rings": count, "dimensions": dict(top), "top_pieces": copies,
            "clipped_lengths": deficient, "power_checks": trials, "strict_comparisons": proper}


def simplex(t, d):
    return comb(t + d - 1, d) if t > 0 else 0


def cube_count(q, d, t):
    return sum((-1) ** i * comb(d, i) * simplex(t - i*q, d) for i in range(d + 1))


def cube_volume(d, s):
    return sum((-1) ** i * comb(d, i) * max(0, s-i) ** d for i in range(d + 1)) / Q(fac(d))


def cubes():
    # With Q generated by x_j^a_j a monomial x^v has weight sum(v_j/a_j).
    # Generate extra terms inside that box. In the monomial extension y_j^q =
    # x_j^a_j, q divisible by all a_j, their degrees are exactly q*w_i.
    # Compare with the weaker q*w_i - d + 1 used in the general argument.
    rng = Random(765)
    counts = discrete = continuous = strict_weights = boxes = 0
    for d in range(1, 8):
        for q in range(1, 9 if d <= 4 else 5):
            hist = Counter(sum(x) for x in product(range(q), repeat=d))
            for t in range(-2, d*q + 4):
                m = sum(n for j, n in hist.items() if j < t)
                assert m == cube_count(q, d, t)
                assert cube_volume(d, Q(t, q)) <= Q(m, q**d)
                assert cube_volume(d, Q(t+d-1, q)) >= Q(m, q**d)
                counts += 1
    for d in range(1, 6):
        for _ in range(60):
            a = [rng.randint(2, 4) for _ in range(d)]
            gens = minimize(x for x in (tuple(rng.randrange(b) for b in a)
                                        for _ in range(6)) if any(x))
            weights = [sum(Q(t, b) for t, b in zip(x, a)) for x in gens]
            strict_weights += len(set(weights)) > 1
            missing = [x for x in product(*map(range, a)) if not contains(gens, x)]
            ell = len(missing)
            volume = prod(a)
            q = d * lcm(*a)
            # Each missing point in the original box has exactly q^d/vol
            # children in the refined cube. Count cutoffs by inclusion-exclusion
            # over translated small boxes, independent of the bound under test.
            block = [q // b for b in a]
            centers = Counter(sum(r * v for r, v in zip(block, x)) for x in missing)
            kernel = Counter({0: 1})
            for stride in block:
                shifted = {r+stride: -v for r, v in kernel.items()}
                kernel.update(shifted)
            coefficients = Counter()
            for x, m in centers.items():
                for j, h in kernel.items():
                    coefficients[x+j] += m*h
            for t in sorted({0, 1, q, q+1, d*q, d*q+1,
                             *(rng.randint(1, d*q) for _ in range(8))}):
                actual = sum(v * simplex(t-j, d) for j, v in coefficients.items())
                assert actual * volume <= ell * q**d
                if t == d*q:
                    assert actual * volume == ell * q**d
                deg = [int(q*w) for w in weights]
                assert all(q*w == j and j >= d for j, w in zip(deg, weights))
                need = cube_count(q, d, t)
                sharp = need - sum(cube_count(q, d, t-j) for j in deg)
                relaxed = need - sum(cube_count(q, d, t-j+d-1) for j in deg)
                assert relaxed <= sharp <= actual
                discrete += 1
            cuts = {Q(j) + w for j in range(d+1) for w in [Q(0)] + weights}
            cuts |= {Q(i, 7) for i in range(7*d+1)}
            for s in sorted(cuts):
                rhs = cube_volume(d, s) - sum(cube_volume(d, s-w) for w in weights)
                assert volume * rhs <= ell
                continuous += 1
            boxes += 1
    for n in range(2, 401):
        s = Q(n, n-1)
        factor = cube_volume(2, s) - (n-2)*cube_volume(2, s-1)
        assert factor * (n-1)**2 == comb(n, 2)
    # Hanes factor at rational optimizers for N that are (d-1)-st powers.
    optima = 0
    for d in range(2, 16):
        for a in range(2, 16):
            n = a**(d-1)
            s = Q(a, a-1)
            assert s**d - n*(s-1)**d == s**(d-1)
            assert fac(d)*(cube_volume(d, s) -
                           (n-d)*cube_volume(d, s-1)) >= s**(d-1)
            optima += 1
    return {"enumerated_cube_cutoffs": counts, "parameter_boxes": boxes,
            "multiple_weights": strict_weights, "finite_root_checks": discrete,
            "rational_volume_checks": continuous, "sharp_planar_examples": 399,
            "rational_optimizers": optima}


def filtered_powers():
    # Use the presentation k[[X,Y]]/(Y_i-f_i(X)) for monomial parameter
    # ideals f_i = X_i^a_i. A monomial X^u has maximum weight attained by
    # replacing all possible copies of f_i by Y_i. Compare every cutoff M*n
    # to ordinary membership in the n-th power of the parameter ideal.
    count = 0
    for a in ((2,), (2, 3), (3, 4), (2, 2, 3), (2, 3, 4), (2, 2, 2, 3)):
        m = 1 + sum(t-1 for t in a)
        for n in range(1, 5):
            generators = power(axes(a), n)
            ell = 0
            for x in product(*(range(t*n) for t in a)):
                highest = sum((u // b)*m + (u % b) for b, u in zip(a, x))
                in_power = contains(generators, x)
                assert (highest >= m*n) == in_power
                ell += not in_power
                count += 1
            assert ell == prod(a)*simplex(n, len(a))
    return {"tested_monomials": count, "tested_quotients": 24}


def rising_num(d, p, denom):
    return prod(p + i * denom for i in range(d))


def inv_lower(d, z, denom):
    # floor(denom * B_d^{-1}(z)), by integer comparisons, never an
    # approximation from above. Integer inverses are therefore exact.
    target = z * (denom**d) * fac(d)
    lo, hi = 0, denom
    while rising_num(d, hi, denom) <= target:
        hi *= 2
    while hi-lo > 1:
        mid = (lo+hi)//2
        if rising_num(d, mid, denom) <= target:
            lo = mid
        else:
            hi = mid
    assert rising_num(d, lo, denom) <= target < rising_num(d, hi, denom)
    return lo


def box_vertices(d, n, prefix=()):
    # x such that prod(x_i+1) <= n.
    if not d:
        yield prefix
    else:
        for t in range(n):
            yield from box_vertices(d-1, n//(t+1), prefix+(t,))


def all_downsets(d, n):
    pts = sorted(box_vertices(d, n), key=lambda u: (sum(u), u))
    single = {x: 1 << i for i, x in enumerate(pts)}
    prev = [(single[x], sum(single[x[:i] + (v-1,) + x[i+1:]]
                            for i, v in enumerate(x) if v)) for x in pts]
    layer = {0}
    rows = []
    for z in range(1, n+1):
        layer = {a | p for a in layer for p, mask in prev
                 if not a & p and a & mask == mask}
        for a in sorted(layer):
            degree = max(sum(x) for x, flag in single.items() if a & flag)
            simplex_set = comb(degree + d, d) == z
            rows.append((z, a, simplex_set))
    return single, rows


def product_checks():
    # For D and E the complements, x is missing from the sum precisely if
    # every split x = a+b has a in D or b in E. Hence there are at most
    # |D|+|E| splits. Encode the b's required in E once for every D and x.
    # Enumeration of all D,E is independent of compression or the proof.
    table = []
    den = 1 << 46
    for d, bound in ((2, 12), (3, 9), (4, 6), (5, 5), (6, 4)):
        ids, rows = all_downsets(d, bound)
        impossible = 1 << len(ids)
        splits = [[(ids.get(a, 0), ids.get(sub(x, a), impossible))
                   for a in product(*(range(j+1) for j in x))]
                  for x in box_vertices(d, 2*bound)]
        radii = {i: inv_lower(d, i, den) for i in range(1, bound+1)}
        limits = {(u, v): rising_num(d, radii[u]+radii[v], den)
                  for u in radii for v in radii}
        unit = fac(d) * den**d
        checks = eq = 0
        for index, (u, a, sa) in enumerate(rows):
            requirements = []
            for decompositions in splits:
                if len(decompositions) > u+bound:
                    continue
                req = 0
                for x, y in decompositions:
                    if not a & x:
                        req |= y
                if not req & impossible:
                    requirements.append(req)
            for v, b, sb in rows[index:]:
                missing = sum((b & req) == req for req in requirements)
                lhs, rhs = missing * unit, limits[u, v]
                assert lhs <= rhs, (d, a, b, missing)
                assert (lhs == rhs) == (sa and sb), (d, a, b, missing)
                checks += 1
                eq += lhs == rhs
        assert checks == comb(len(rows)+1, 2)
        table.append(dict(d=d, max_length=bound, nonempty_downsets=len(rows),
                          unordered_pairs=checks, equality=eq))
    return {"cases": table, "all_pairs": sum(row["unordered_pairs"] for row in table),
            "inverse_denominator": den}


def slicing_checks():
    # At fixed h>1 compare the quantities B_{d-1}^{-1}(B_d(x)-B_d(x-h))/x
    # on two rational abscissae, using certified disjoint rational intervals.
    den = 1 << 72
    comparisons = 0
    for d in range(2, 41):
        for h in (Q(1), Q(101, 100), Q(4, 3), Q(5, 3), Q(2), Q(7), Q(100)):
            previous = None
            for delta in (Q(0), Q(1, 19), Q(1, 2), Q(1), Q(5), Q(70), Q(1000)):
                x = h + delta
                z = (prod(x+j for j in range(d))-prod(x-h+j for j in range(d)))/fac(d)
                floor = inv_lower(d-1, z, den)
                lower, upper = Q(floor, den)/x, Q(floor+1, den)/x
                assert lower <= 1+(h-1)/(d-1) and upper > 1
                if h == 1:
                    assert lower <= 1 < upper
                elif previous is not None:
                    assert previous < lower
                    comparisons += 1
                previous = upper
    return {"strict_rational_comparisons": comparisons, "largest_dimension": 40,
            "inverse_denominator": den}


def main():
    if not __debug__:
        raise RuntimeError("Run without -O: the consistency checks use assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save", action="store_true")
    result = {}
    args = parser.parse_args()
    for fn in (rounding, rational_tests, polyhedra, monomial_rings, cubes, filtered_powers,
               product_checks, slicing_checks):
        result[fn.__name__] = fn()
        print("PASS", fn.__name__, flush=True)
    output = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.save:
        Path(__file__).with_name("verification_lech.json").write_text(output, encoding="utf-8")
    print(output, end="")


if __name__ == "__main__":
    main()
