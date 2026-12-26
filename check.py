"""Independent exact checks, using the Python standard library."""
from functools import cache
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt, lcm


def matching_sizes(adj):
    # Enumerate all maximal matchings. At the end, no two skipped vertices
    # may be adjacent, since they would supply an edge we could add.
    @cache
    def go(available, skipped):
        if not available:
            return {0}
        i = (available & -available).bit_length()-1
        rest = available ^ (1 << i)
        ans = set()
        if not (skipped & adj[i]):
            ans.update(go(rest, skipped | (1 << i)))
        choices = rest & adj[i]
        while choices:
            v = choices & -choices
            choices -= v
            ans.update(1+x for x in go(rest ^ v, skipped))
        return ans

    ans = go((1 << len(adj))-1, 0)
    go.cache_clear()
    return ans


def connected(adj):
    s = 1
    while True:
        old = s
        for i, m in enumerate(adj):
            if s & (1 << i):
                s |= m
        if s == old:
            return s == (1 << len(adj))-1


def graph(n, edges):
    adj = [0]*n
    for i, j in edges:
        assert i != j and not adj[i] & (1 << j)
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    return adj


def check(n):
    all_edges = list(combinations(range(n), 2))
    unit = lcm(*range(2, 2*n))
    count = 0
    best_min = best_max = Q(0)
    for mask in range(1 << len(all_edges)):
        if mask.bit_count() < n-1:
            continue
        e = [p for j, p in enumerate(all_edges) if mask & (1 << j)]
        adj = graph(n, e)
        if not connected(adj):
            continue
        d = list(map(int.bit_count, adj))
        H = sum(2*unit//(d[u]+d[v]) for u, v in e)
        sizes = matching_sizes(adj)
        spread = max(d)-min(d)
        b = max(4, 1+isqrt(spread-1) if spread else 0)
        assert 4*unit*max(sizes) <= (b+8)*H
        best_min = max(best_min, Q(unit*min(sizes), H))
        best_max = max(best_max, Q(unit*max(sizes), H))
        count += 1
    print(n, count, best_min, best_max)
    return count


def model(q, m):
    e = [(i, q+i) for i in range(q)] + [(i, 2*q+j) for i in range(q) for j in range(m)]
    adj = graph(2*q+m, e)
    d = list(map(int.bit_count, adj))
    assert connected(adj) and max(d)-min(d) == q-1
    assert sum(Q(2, d[i]+d[j]) for i, j in e) == q*(Q(2, m+2)+Q(2*m, q+m+1))
    assert matching_sizes(adj) == {q}


if __name__ == '__main__':
    print('vertices, connected labelled graphs, max saturation/H, max matching number/H')
    total = sum(check(n) for n in range(2, 7))
    assert total == 1+4+38+728+26704
    print('total', total)
    for q in range(3, 10):
        for m in range(1, min(q, 4)):
            model(q, m)
    print('20 explicit bipartite models checked')
    print('m, q, saturation/H, lower bound, upper bound')
    for m in (4, 10, 40, 100, 1000, 10**6):
        q = m*m+1
        ratio = 1/(Q(2, m+2)+Q(2*m, q+m+1))
        assert Q(m, 4) <= ratio <= Q(m+8, 4)
        print(m, q, ratio, Q(m, 4), Q(m+8, 4))
    print('degree spread, first example beating the constant 1 along the square family')
    for m in range(2, 21):
        q = m*m+1
        ratio = 1/(Q(2, m+2)+Q(2*m, q+m+1))
        if ratio > 1:
            print(m*m, ratio)
            break
