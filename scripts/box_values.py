"""Independent rational check of exact losses and of uncoupled stars."""

from fractions import Fraction as F
from itertools import product
from random import Random

from verify import mesh, pool

half = F(1, 2)
bits = list(product((0, 1), repeat=2))


def value(x, y, rho):
    return x * x + y * y + 2 * rho * x * y


def minimum(x, y, corner, rho):
    """Enumerate the interior solution and the four edges of one box."""
    a, b = (half * corner[0] - x, half * corner[1] - y)
    if a <= 0 <= a + half and b <= 0 <= b + half:
        return F(0)

    def clip(z, low):
        return min(low + half, max(low, z))

    return min(
        [value(u, clip(-rho * u, b), rho) for u in (a, a + half)]
        + [value(clip(-rho * v, a), v, rho) for v in (b, b + half)]
    )


def check(z, rho):
    costs = [[value(x - i, y - j, rho) for i, j in bits] for x, y in z]
    totals = {
        idx: sum(c[i] for c, i in zip(costs, idx))
        for idx in product(range(4), repeat=len(z))
    }
    center = sum(value(x - half, y - half, rho) for x, y in z)
    if center in totals.values() or len(set(totals.values())) != len(totals):
        return False
    if center < min(totals.values()):
        return True
    stable = [
        idx
        for idx, t in totals.items()
        if t < center
        and all(
            t < totals[idx[:j] + (i ^ mask,) + idx[j + 1 :]]
            for j, i in enumerate(idx)
            for mask in (1, 2)
        )
    ]
    direct = min(
        sum(minimum(x, y, bits[i], rho) for (x, y), i in zip(z, idx)) for idx in stable
    )
    formula = F(0)
    for x, y in z:
        u, v = x - int(x > half), y - int(y > half)
        a, b = sorted((abs(u), abs(v)), reverse=True)
        if u * v > 0 and a + rho * b > half:
            formula += (1 - rho * rho) * (half - a) ** 2
    assert formula == direct
    return True


def run():
    for n in range(1, 101):

        def objective(z, n=n):
            x, y = z
            return n * (x - half - F(1, 16 * n)) ** 2 + (n + 1) * (y - F(1, 4)) ** 2

        assert pool(mesh(0, -1, 1), objective) == {(0, 0)}
        assert {(F(1, 4), F(1, 4)), (F(3, 4), F(1, 4))} <= pool(
            mesh(2, -1, 1), objective
        )
    print("Uncoupled coarse and fine stars checked for n=1,...,100.")
    rng = Random(786)
    checked = 0
    for pairs in (1, 2, 3, 4):
        for rho in (F(1, 20), F(2, 5), F(9, 10)):
            for _ in range(50):

                def draw():
                    return F(rng.randrange(1, 1000003), 1000003)

                assert check([(draw(), draw()) for _ in range(pairs)], rho)
                checked += 1
    print(checked, "rational block cases matched direct box optimization.")


if __name__ == "__main__":
    run()
