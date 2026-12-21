"""Rational polygon clipping. No third-party dependencies."""

from fractions import Fraction as F
from itertools import product


def area(poly):
    edges = zip(poly, poly[1:] + poly[:1])
    return abs(sum((x * v - y * u for (x, y), (u, v) in edges), F(0))) / 2


def clip(poly, a, b, d):
    out = []
    for p, r in zip(poly, poly[1:] + poly[:1]):
        x, y = p
        u, v = r
        c = a * x + b * y - d
        e = a * u + b * v - d
        if c <= 0:
            out.append(p)
        if c * e < 0:
            t = F(c, c - e)
            out.append((x + t * (u - x), y + t * (v - y)))
    return out


def region(a, c, b, kind):
    h = F(1, 2)
    poly = [(-h, -h), (h, -h), (h, h), (-h, h)]
    for i, j in product((-1, 1), repeat=2):
        poly = clip(
            poly, 4 * (a * i + c * j), 4 * (c * i + b * j), a + b + 2 * c * i * j
        )
    if kind == "corner":
        for sign in (-1, 1):
            poly = clip(poly, 2 * sign * a, 2 * sign * c, a)
            poly = clip(poly, 2 * sign * c, 2 * sign * b, b)
    return poly


def clipped_initial(a, c, b):
    """Intersect the losing half-cell with the corner's winning inequalities."""
    a, b = sorted((a, b))
    c = abs(c)
    h = F(1, 2)
    poly = [(h, 0), (1, 0), (1, 1), (h, 1)]
    poly = clip(poly, 2 * a, -2 * c, a)
    poly = clip(poly, -2 * c, 2 * b, b)
    poly = clip(poly, 4 * (a - c), 4 * (b - c), a + b - 2 * c)
    return 2 * area(poly)


def one(a, c, b):
    if b < a:
        a, b = b, a
    c = abs(c)
    if not c or a == b:
        return F(0)
    B = F(b - a, 4 * (b - c))
    D = F(a * b - c * c, c * (b - c))
    u = min(F(1, 2), B / D)
    return 2 * B * u - D * u * u


def local(a, c, b):
    return 1 - sum(area(region(a, c, b, k)) for k in ["center", "corner"])


if __name__ == "__main__":
    for A in [(4, 6, 13), (4, 2, 5), (8, 1, 9), (4, 2, 4), (4, 0, 11), (100, 109, 119)]:
        assert clipped_initial(*A) == one(*A)
        print(
            A,
            "first",
            one(*A),
            "interior",
            local(*A),
            "success regions",
            [area(region(*A, k)) for k in ["center", "corner"]],
        )
    assert local(4, 6, 13) == F(37, 128) and one(4, 6, 13) == F(19, 84)
    for n in range(1, 101):
        args = n * n, n * (n + 1), (n + 1) ** 2 + 1
        assert clipped_initial(*args) == one(*args)
        assert one(*args) == F(2 * n * n + 3 * n + 2, 4 * (n + 1) * (n + 2))
        assert local(*args) == 1 - F(2, n + 2)
    print("First and interior formulas checked on the first 100 tilted matrices.")
