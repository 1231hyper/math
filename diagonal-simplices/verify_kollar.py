"""Exact chamber proof for the closed simplex (Appendix of diagonal_simplices).

Python 3.9+ and NumPy. All lattice rays, masks and intersections use Python
integers. Only small signed floor tables are vectorized, with range checks.
Run python -I -B verify_kollar.py --through 7 --save for the short run.
Larger dimensions take much longer. There is no randomization or LP oracle.
"""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import accumulate, chain, product
import json
from math import comb, gcd
from pathlib import Path

import numpy as np


def compositions(d, degree):
    if d == 1:
        yield (degree,)
        return
    for t in range(degree+1):
        for v in compositions(d-1, degree-t):
            yield (t,) + v


def forms(d):
    """Omit ternary vectors. Group the rest by support and multiset."""
    family = defaultdict(list)
    tau = total = 0
    for r in compositions(d, d):
        p = tuple(x-1 for x in r)
        total += 1
        if max(p) <= 1:
            tau += 1
            continue
        key = tuple(j for j, x in enumerate(p) if x), tuple(sorted(p))
        # b_1 = 0, b_i = (g_1 + ... + g_{i-1}) / sum(g).
        f = tuple(-sum(p[:i+1]) for i in range(d))
        family[key].append(f)
    groups = list(family.values())
    assert total == comb(2*d-1, d)
    assert tau == sum(comb(d, 2*i)*comb(2*i, i) for i in range(d//2+1))
    assert all(all(sum(k) == 0 for k in zip(*group)) for group in groups)
    return groups, tau


def initial(d):
    # Scale the largest (last) gap to one. Extreme rays over a unit cube.
    return [(x+(1,), sum(1 << (2*i+t) for i, t in enumerate(x)))
            for x in product(range(2), repeat=d-1)]


def split(rays, normal, flag):
    """Intersect each crossing edge with the new wall; retain both sides."""
    pos, neg, face = [], [], []
    for v, mask in rays:
        s = sum(a*b for a, b in zip(v, normal))
        if s == 0:
            face.append((v, mask | flag))
        elif s > 0:
            pos.append((v, mask, s))
        else:
            neg.append((v, mask, s))
    assert pos and neg
    for v, mask, f in pos:
        for w, other, g in neg:
            common = mask & other
            # The two vertices are adjacent iff the smallest common face
            # has exactly two vertices. Nonfacet inequalities are harmless.
            if sum(1 for _, a in rays if a & common == common) > 2:
                continue
            z = tuple(f*b-g*a for a, b in zip(v, w))
            scale = gcd(*z)
            assert scale > 0
            z = tuple(t//scale for t in z)
            face.append((z, common | flag))
    assert face
    return [face + [(v, mask) for v, mask, _ in side] for side in (pos, neg)]


def certify(d, verbose=False):
    groups, tau = forms(d)
    base = (tau+1)//2
    target = 1 + sum(comb(2*i-1, i) for i in range(1, d))
    vectors = list(chain.from_iterable(groups))
    end = tuple(accumulate(map(len, groups)))
    begin = np.array((0,) + end[:-1], dtype=np.int64)
    lengths = np.diff(np.array((0,) + end, dtype=np.int64))
    matrix = np.array(vectors, dtype=np.int64)
    assert len(vectors) < 10000 and max(map(len, groups)) < 10000
    assert np.max(np.abs(matrix)) < d <= 8
    stats = Counter()
    tree = sha256()

    @lru_cache(4096)
    def floors(v):
        mass = sum(v)
        assert min(v) >= 0 and 0 < mass*d < 2**59
        stats['largest_mass'] = max(mass, stats['largest_mass'])
        # Every dot product and partial sum has absolute value < d*mass.
        # All floor values lie in [-d,d], hence fit into int8.
        a = matrix @ np.array(v, dtype=np.int64)
        return np.array([a//mass, (a-1)//mass], dtype=np.int8)

    def visit(rays, depth):
        stats['nodes'] += 1
        stats['max_vertices'] = max(stats['max_vertices'], len(rays))
        stats['max_depth'] = max(stats['max_depth'], depth)
        assert len(rays) < 100000
        if verbose and stats['nodes'] % 50000 == 0:
            print(d, stats['nodes'], 'nodes', flush=True)
        entries = np.array([floors(v) for v, _ in rays])
        # Upper bounds for floors are ceilings at vertices minus 1:
        # a generic point on the normalized slice is in the relative interior.
        upper = entries[:, 1, :].max(axis=0).astype(np.int64)
        costs = np.add.reduceat(upper, begin)
        bound = base + int(np.maximum(1, -costs).sum())
        if bound >= target:
            stats['leaves'] += 1
            stats['minimum'] = min(stats.get('minimum', bound), bound)
            tree.update(('L%d ' % bound).encode('ascii'))
            return
        lower = entries[:, 0, :].min(axis=0).astype(np.int64)
        candidates = np.flatnonzero(upper > lower)
        if not len(candidates):
            witness = tuple(map(sum, zip(*(v for v, _ in rays))))
            raise AssertionError((d, bound, target, witness))

        # A deterministic heuristic to pick a crossing integer wall. Its
        # efficiency affects runtime only. Dot products in split check both
        # open sides are present before recursing.
        group = np.searchsorted(begin, candidates, side='right') - 1
        weight = 1000000*np.maximum(0, 1+costs[group]) + lengths[group]
        best = candidates[weight == weight.min()]
        h = (upper[best]+lower[best]+1)//2
        left = (entries[:, 0, best] < h).sum(axis=0, dtype=np.int64)
        right = (entries[:, 1, best] >= h).sum(axis=0, dtype=np.int64)
        score = np.minimum(left, right)*len(rays) + left + right
        j = int(best[score.argmax()])
        cut = int((upper[j]+lower[j]+1)//2)
        normal = tuple(t-cut for t in vectors[j])
        tree.update(('S%d,%d ' % (j, cut)).encode('ascii'))
        for side in split(rays, normal, 1 << (2*d+depth)):
            visit(side, depth+1)

    visit(initial(d), 0)
    assert 2*stats['leaves'] == stats['nodes']+1
    assert stats['minimum'] == target
    stats.update(dict(dimension=d, tau=tau, target=target,
                      groups=len(groups), forms=len(vectors),
                      closed_minimum=target+comb(2*d-1, d)))
    result = dict(stats)
    result['preorder_sha256'] = tree.hexdigest()
    floors.cache_clear()
    return result


def main():
    if not __debug__:
        raise RuntimeError('Run without -O. All checks must be enabled.')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--through', type=int, choices=range(5, 9), default=7)
    p.add_argument('--save', action='store_true')
    p.add_argument('--verbose', action='store_true')
    args = p.parse_args()
    data = {}
    for d in range(5, args.through+1):
        data[d] = certify(d, args.verbose)
        print('PASS', json.dumps(data[d], sort_keys=True), flush=True)
    if args.save:
        name = 'chambers_through_%d.json' % args.through
        Path(__file__).with_name(name).write_text(
            json.dumps(data, indent=2, sort_keys=True)+'\n', encoding='utf-8')


if __name__ == '__main__':
    main()
