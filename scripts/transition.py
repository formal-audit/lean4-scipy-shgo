"""Evaluate the exact exclusion event using independent two-variable blocks.
The large runs do not materialize a full SciPy mesh. The small runs use a
separate exhaustive check against all one-bit-stable corners.
"""

from itertools import product
from math import erf, sqrt

import numpy as np


def reduction(z, rho):
    r = z - np.rint(z)
    x = 2 * np.max(abs(r), axis=2)
    y = 2 * np.min(abs(r), axis=2)
    same = r[:, :, 0] * r[:, :, 1] > 0
    gain = np.where(same, np.maximum(x + rho * y - 1, 0.0), 0.0)

    def cost(w):
        return ((w * w).sum(axis=2) + 2 * rho * w[:, :, 0] * w[:, :, 1]).sum(axis=1)

    diff = cost(z - 0.5) - cost(r) + gain.sum(axis=1)
    missed = (diff > 0) & (gain.max(axis=1) > 0)
    dist = (((1 - x) ** 2 / 4) * (gain > 0)).sum(axis=1)
    return missed, dist


def exhaustive(z, rho):
    d = z.size
    corners = np.array(list(product((0, 1), repeat=d))).reshape(-1, d // 2, 2)

    def loss(w):
        return ((w * w).sum(axis=-1) + 2 * rho * w[..., 0] * w[..., 1]).sum(axis=-1)

    f = loss(z - corners)
    if f.min() > loss(z - 0.5):
        return False
    rounded = np.argmin(((corners - z) ** 2).sum(axis=(1, 2)))
    stable = [
        i
        for i, t in enumerate(f)
        if t < loss(z - 0.5) and all(t < f[i ^ (1 << j)] for j in range(d))
    ]
    return rounded not in stable


def run():
    rng = np.random.default_rng(20261220)
    for b in (1, 2, 3, 4, 5):
        for rho in (0.02, 0.4, 0.9):
            z = rng.random((40, b, 2))
            assert np.array_equal(reduction(z, rho)[0], [exhaustive(t, rho) for t in z])
    print("600 small product cases matched exhaustive enumeration")
    print("b,rho,trials,observed,asymptotic_expression,mean_distance,expected_distance")
    for b in (16, 128, 1024, 8192):
        for power in (1.0, 0.5, 0.25, 0.125):
            rho = b ** (-power)
            hits = dist = 0
            for _ in range(32):
                m, e = reduction(rng.random((64, b, 2)), rho)
                hits += m.sum()
                dist += e.sum()
            proxy = (1 + erf(sqrt(b / 3) * rho * rho / (1 + rho))) / 2 - 0.5 * (
                1 - rho / (2 * (1 + rho))
            ) ** b
            print(
                f"{b},{rho:.7f},2048,{hits / 2048:.6f},{proxy:.6f},"
                f"{dist / 2048:.8g},{b * (rho / (1 + rho)) ** 3 / 48:.8g}",
                flush=True,
            )


if __name__ == "__main__":
    run()
