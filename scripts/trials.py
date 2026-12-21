"""Reproduce the random translations with default SciPy SHGO. See the PDF."""

import numpy as np
import scipy
from scipy.optimize import shgo


def trial(n, d, seed):
    rng = np.random.default_rng(seed)
    misses = fail = wrong = 0
    vals = []
    for i in range(n):
        z = rng.random(d)

        def f(w, z=z):
            v = w - z
            x, y = v[::2], v[1::2]
            return np.sum((2 * x + 3 * y) ** 2 + 4 * y * y)

        r = shgo(f, [(0, 1)] * d)
        fail += int(not r.success)
        wrong += int(r.fun > 1e-8)
        vals.append(r.fun)
        if d == 2:
            x, y = z
            a, b = (1 - x, y) if x < 0.5 else (x, 1 - y)
            event = 4 * a - 6 * b < 2 and -2 * a + 7 * b < 1.25
            misses += int(event)
            if event != (r.fun > 1e-8):
                print("mismatch", i, z, r.fun)
    print(
        "d",
        d,
        "n",
        n,
        "seed",
        seed,
        "predicted" if d == 2 else "na",
        misses,
        "wrong",
        wrong,
        "failed",
        fail,
        "mean",
        np.mean(vals),
        "max",
        max(vals),
        flush=True,
    )


if __name__ == "__main__":
    print(np.__version__, scipy.__version__)
    for d, n in [(2, 2000), (4, 1000), (6, 500), (8, 100)]:
        trial(n, d, 4200 + d)
