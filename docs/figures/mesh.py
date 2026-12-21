"""Draw the exact strict minima and the first shifted search box."""

import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
from verify import Q, mesh, pool

ink = "#173b55"
teal = "#00776b"
rust = "#b53e20"
side = 216
svg = [
    '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 326" role="img" aria-labelledby="title desc">',
    '<title id="title">Quadratic minima on centered and shifted meshes</title>',
    (
        '<desc id="desc">Refinement gives strict minima with stars missing the origin. '
        "On the shifted domain the seed box touches the level curve at the restricted optimum.</desc>"
    ),
    '<rect width="900" height="326" rx="9" fill="#fafaf7"/>',
]


def label(y, title, size, weight=400):
    svg.append(
        f'<text x="108" y="{y}" text-anchor="middle" font-family="DejaVu Sans, sans-serif" '
        f'font-weight="{weight}" font-size="{size}" fill="{ink}">{title}</text>'
    )


def dot(x, y, color, r, border="none"):
    svg.append(
        f'<circle cx="{x}" cy="{y}" r="{r}" fill="{color}" stroke="{border}" stroke-width="2"/>'
    )


def panel(left, level, high, title, caption):
    scale = Fraction(side, high + 1)
    graph = mesh(level, -1, high)
    strict = pool(graph, Q)

    def coords(p):
        x, y = p
        return int((x + 1) * scale), int((high - y) * scale)

    svg.append(f'<g transform="translate({left},54)">')
    label(-22, title, 17, 600)
    label(248, caption, 15)
    if high == 1:
        for p in sorted(strict - {(0, 0)}):
            x, y = coords(p)
            width = side // (2**level)
            svg.append(
                f'<rect x="{x - width // 2}" y="{y - width // 2}" width="{width}" height="{width}" fill="#f6cebc"/>'
            )
    else:
        svg.append('<rect x="108" y="108" width="108" height="108" fill="#f6cebc"/>')
    for p in sorted(graph):
        x, y = coords(p)
        for q in sorted(graph[p]):
            if p < q:
                a, b = coords(q)
                svg.append(
                    f'<path d="M{x} {y}L{a} {b}" stroke="#8196a2" stroke-width="1.45"/>'
                )
    if high == 2:
        # The ellipse Q = 4/13 is tangent to x = 1/2 at (1/2, -3/13).
        svg.append(
            f'<circle r="1" transform="matrix(36 {216 / 13} 0 {144 / 13} 72 144)" fill="none" stroke="{teal}" stroke-width="0.075"/>'
        )
        svg.append(f'<path d="M108 108v108" stroke="{rust}" stroke-width="2.5"/>')
        dot(108, 144 + 216 / 13, "white", 5, rust)
    for p in sorted(graph):
        dot(*coords(p), ink, 3.1)
    for p in sorted(strict - {(0, 0)}):
        dot(*coords(p), rust, 7.5, "white")
    dot(*coords((0, 0)), teal, 7.5, "white")
    svg.append("</g>")


panel(42, 0, 1, "Coarse mesh", "Only the origin wins")
panel(342, 2, 1, "Refined mesh", "False stars in orange")
panel(642, 0, 2, "Shifted domain", "The box ends at x = ½")
svg.append("</svg>")
print("\n".join(svg))
