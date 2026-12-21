"""Independent count check using full candidate graphs for random targets."""

import numpy as np
from geometry import local, one
from verify import mesh


def graph(m):
    g = mesh(m.bit_length() - 1, a=0, b=1)
    assert len(g) == m * m + (m + 1) ** 2
    idx = {v: i for i, v in enumerate(g)}
    pts = np.array(list(idx), dtype=float)
    edges = np.array([(idx[x], idx[y]) for x in g for y in g[x] if idx[x] < idx[y]])
    return pts, edges


def exclusions(pts, edges, m, targets, a, c, b):
    i, j = edges.T
    total = 0
    for off in range(0, len(targets), 256):
        s = targets[off : off + 256]
        delta = s[:, None, :] - pts
        x, y = delta.transpose(2, 0, 1)
        q = a * x * x + 2 * c * x * y + b * y * y
        alive = np.maximum(np.abs(x), np.abs(y)) <= 0.5 / m
        # Eliminate each edge's losing endpoint. Targets here have no ties.
        assert (q[:, i] != q[:, j]).all()
        mask = np.where(q[:, i] > q[:, j], i, j)
        alive[np.arange(len(s))[:, None], mask] = False
        total += int((~alive.any(axis=1)).sum())
    return total


if __name__ == "__main__":
    rng = np.random.default_rng(317)
    for m in (1, 2, 4, 8, 16):
        pts, edges = graph(m)
        # Place the target in a cell without boundary vertices for m>=4.
        targets = rng.random((8192, 2))
        if m >= 4:
            targets = (targets + m // 2) / m
        for a, c, b in [(4, 6, 13), (4, 2, 4), (100, 110, 122), (10000, 10100, 10202)]:
            k = exclusions(pts, edges, m, targets, a, c, b)
            pred = one(a, c, b) if m == 1 else local(a, c, b) if m >= 4 else None
            print(
                "m",
                m,
                "matrix",
                a,
                c,
                b,
                "misses",
                k,
                "/ 8192",
                round(k / 8192, 6),
                "predicted",
                float(pred) if pred is not None else "boundary mixture",
            )
            if pred is not None:
                assert abs(k / 8192 - float(pred)) < 0.035
