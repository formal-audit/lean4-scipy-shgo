"""Exact checks and SciPy reproductions for the research note. Python 3.10+."""

import argparse
from fractions import Fraction as F
from itertools import product

B = [(-1, 2)] * 2


def Q(z):
    x, y = z
    return (2 * x + 3 * y) ** 2 + 4 * y * y


def P(z):
    x, y = z
    return 4 * x * x + 9 * x * y + 7 * y * y + (x + 5 * y) ** 4 / 512


def H(z):
    x, y = z
    q = 4 * x * x + 9 * x * y + 7 * y * y
    return q * (81 - q)


def mesh(k, a=-1, b=2):
    """Return undirected edges of m by m squares with four spokes each."""
    m = 2**k
    h = F(b - a, 2 * m)
    g = {}

    def edge(z, w):
        g.setdefault(z, set()).add(w)
        g.setdefault(w, set()).add(z)

    for i, j in product(range(m), repeat=2):
        x, y = a + (2 * i + 1) * h, a + (2 * j + 1) * h
        v = [(x - h, y - h), (x + h, y - h), (x + h, y + h), (x - h, y + h)]
        for z, w in zip(v, v[1:] + v[:1]):
            edge(z, w)
            edge(z, (x, y))
    assert len(g) == m * m + (m + 1) ** 2
    return g


def pool(g, f):
    values = {v: f(v) for v in g}
    return {v for v in g if all(values[v] < values[w] for w in g[v])}


def exact(depth):
    assert 2 * (F(5, 28) + F(1, 3)) * F(1, 2) + (F(2, 7) - F(2, 3)) * F(3, 4) == F(
        19, 84
    )
    assert Q((F(1, 2), F(-3, 13))) == F(4, 13)
    assert pool(mesh(0, -1, 1), Q) == {(0, 0)}
    z = (F(3, 4), F(-1, 4))
    g = mesh(2, -1, 1)
    assert sorted(Q(w) for w in g[z]) == [1, F(5, 4), F(5, 4), 4]
    assert pool(g, Q) == {z, (-z[0], -z[1]), (0, 0)}
    assert 6561 < 512 * 16 * F(3, 2)
    for k, scale, table in [
        (0, 512, [[13729, None, 61696], [None, 2641, None], [11536, None, 2641]]),
        (
            1,
            131072,
            [
                [3514624, None, 8092432, None, 15794176],
                [None, 1429504, None, 4906000, None],
                [165136, None, 676096, None, 3611152],
                [None, 165136, None, 507904, None],
                [2953216, None, 563728, None, 676096],
            ],
        ),
    ]:
        spacing = F(3, 2 ** (k + 1))
        values = {
            (-1 + i * spacing, 2 - j * spacing): a
            for j, row in enumerate(table)
            for i, a in enumerate(row)
            if a is not None
        }
        assert values == {v: scale * P(v) for v in mesh(k)}

    for k in range(depth + 1):
        t = F(1, 2**k)
        g = mesh(k)
        assert pool(g, P) == ({(F(5, 4), F(-1, 4))} if k == 1 else set())
        assert pool(g, H) == {(2, 2)}
        s = (-1) ** k * t
        assert min(map(P, g)) == 5 * t * t + F(81, 512) * t**4
        assert min(map(H, g)) == min(80, 5 * t * t * (81 - 5 * t * t))
        assert (s / 2, s / 2) in g[(2 * s, -s)]
        assert P((s / 2, s / 2)) == P((2 * s, -s))
        assert all(abs(x) > F(3, 2) * t or abs(y) > F(3, 2) * t for x, y in pool(g, Q))
        assert (2 * s, -s) in pool(g, Q)
        assert min(map(Q, g)) == 5 * t * t
        assert Q((s / 2, -3 * s / 13)) == F(4, 13) * t * t
        print("level", k, "vertices", len(g), "best P", float(min(map(P, g))))
    print("Exact rational checks passed.")


def run(depth, audit):
    import numpy as np
    import scipy
    from scipy.optimize import shgo

    print("Runtime", scipy.__version__, np.__version__)
    r = shgo(Q, B)
    print("Default Q on [-1,2]^2", r.success, r.x, r.fun)
    assert r.success and abs(r.fun - 4 / 13) < 1e-8
    r = shgo(Q, [(-1, 1)] * 2, n=41)
    print("Q on [-1,1]^2, xl", r.xl)
    assert r.success and len(r.xl) == 3 and r.fun < 1e-8
    if audit:
        from scipy.optimize._shgo import SHGO

        sh = SHGO(P, B, n=None, iters=depth + 1)
        cumulative = SHGO(P, B, n=None, iters=depth + 1)
    for k in range(depth + 1):
        t = 2.0 ** (-k)
        n = (2**k + 1) ** 2 + 4**k
        if audit:
            sh.iterate_complex()
            g = mesh(k)
            fresh = SHGO(H, B, n=n, iters=1)
            fresh.iterate_complex()
            for model in (sh, fresh):
                assert len(g) == model.HC.V.size()
                for v in model.HC.V.cache.values():
                    assert g[v.x] == {w.x for w in v.nn}
            cumulative.iterate()
            assert len(g) == cumulative.HC.V.size()
            for v in cumulative.HC.V.cache.values():
                # The star of a processed vertex can include the vertex itself.
                assert g[v.x] == {w.x for w in v.nn if w.x != v.x}
        samples = []

        def logged(z, samples=samples):
            samples.append(P(z))
            return samples[-1]

        p = shgo(logged, B, n=None, iters=k + 1)
        assert min(samples) <= 5 * t * t + 81 / 512 * t**4
        if k == 0:
            assert not p.success
        else:
            assert p.success and p.x[0] >= 0.5 - 1e-10 and p.fun >= 31 / 112 - 1e-10
        h = shgo(H, B, n=n)
        assert h.success and abs(h.fun - 80) < 1e-8
        print(
            "vertices",
            n,
            "P success",
            p.success,
            "returned",
            p.fun,
            "best seen",
            min(samples),
            "H fresh run",
            h.fun,
        )
    if audit:
        for d in range(2, 10):
            sh = SHGO(lambda x: x[0], [(0, 1)] * d, n=100, iters=1)
            sh.iterate_complex()
            vs = sh.HC.V.cache
            assert len(vs) == 2**d + 1
            assert len(vs[(0.5,) * d].nn) == 2**d
            for x in product((0, 1), repeat=d):
                neighbours = {w.x for w in vs[x].nn}
                for i in range(d):
                    assert x[:i] + (1 - x[i],) + x[i + 1 :] in neighbours
    print("SciPy checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=6)
    parser.add_argument("--exact-only", action="store_true")
    parser.add_argument("--audit-graph", action="store_true")
    args = parser.parse_args()
    exact(args.depth)
    if not args.exact_only:
        run(args.depth, args.audit_graph)
