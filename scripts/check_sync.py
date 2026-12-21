"""Check the statement interface, result references and recorded transition law."""

import csv
import json
import math
import re
from fractions import Fraction
from pathlib import Path
from statistics import NormalDist

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "docs/paper"
PALOMAR = ROOT / "Palomar"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def interface():
    config = json.loads((PALOMAR / "comparator.json").read_text())
    names = config["theorem_names"]
    require(len(set(names)) == len(names), "Repeated Comparator name")
    require(
        set(config["permitted_axioms"])
        == {"propext", "Quot.sound", "Classical.choice"},
        "Unexpected Comparator axioms",
    )
    texts = {}
    for key in ("challenge_module", "solution_module"):
        module = config[key]
        path = ROOT / (module.replace(".", "/") + ".lean")
        src = path.read_text()
        goals = re.findall(r"^theorem (\w+)\b", src, re.MULTILINE)
        require(
            "namespace ShgoChallenge\n" in src
            and names == ["ShgoChallenge." + name for name in goals],
            f"Comparator targets differ from {path}",
        )
        texts[key] = src
    shared = (ROOT / "Shgo/Defs.lean").read_text().split("@[expose]", 1)[1]
    challenge = texts["challenge_module"]
    require(
        shared == challenge.split("@[expose]", 1)[1].split("\nopen Shgo\n", 1)[0],
        "Challenge definitions differ from Shgo/Defs.lean",
    )
    require(
        len(challenge.splitlines()) <= 1000 and len(challenge.encode()) <= 100 * 1024,
        "Challenge exceeds the Palomar size limit",
    )
    imports = set(
        re.findall(
            r"^import all (.+)$",
            (ROOT / "scripts/Audit.lean").read_text(),
            re.MULTILINE,
        )
    )
    library = {"Shgo." + p.stem for p in (ROOT / "Shgo").glob("*.lean")}
    require(
        imports == library | {"Shgo", config["solution_module"]},
        "Audit import mismatch",
    )
    metadata = (PALOMAR / "formalization.yaml").read_text()
    rows = re.findall(
        r'^\s+- source: "([^"]+)"\n +lean: (\S+)\n +module: (\S+)\n +status: proved$',
        metadata,
        re.MULTILINE,
    )
    require(
        [(n, m) for _, n, m in rows] == [(n, config["solution_module"]) for n in names],
        "Palomar alignment differs from Comparator",
    )
    return {label for label, _, _ in rows}


def manuscript(sources):
    inputs = re.findall(r"\\input\{([^}]+)\}", (PAPER / "main.tex").read_text())
    docs = (ROOT / "docs/results.md").read_text()
    paper = "\n".join((PAPER / (name + ".tex")).read_text() for name in inputs)
    labels = re.findall(r"\\label\{([^}]+)\}", paper)
    require(len(set(labels)) == len(labels), "Duplicate manuscript label")
    require(
        not (sources - set(labels)),
        f"Unknown manuscript labels {sources - set(labels)}",
    )
    for section, name in enumerate((n for n in inputs if n.startswith("sections/")), 1):
        tex = (PAPER / (name + ".tex")).read_text()
        results = re.findall(r"\\begin\{(thm|prop)\}", tex)
        require(
            len(results) == tex.count(r"\begin{proof}"),
            f"Check proof coverage in {name}",
        )
        for index, kind in enumerate(results, 1):
            title = "Theorem" if kind == "thm" else "Proposition"
            reference = f"{title} {section}.{index}"
            require(
                reference in docs, f"Missing result in docs/results.md: {reference}"
            )
    for file in [
        ROOT / "README.md",
        *(ROOT / "docs").rglob("*.md"),
        ROOT / "scripts/README.md",
    ]:
        for link in re.findall(r"\]\(([^)]+)\)", file.read_text()):
            path = link.split("#", 1)[0]
            if path and "://" not in path:
                require((file.parent / path).exists(), f"Broken link in {file}: {link}")


def transitions():
    # Use Φ directly as a check on the erf implementation in transition.py.
    tex = (PAPER / "sections/experiments.tex").read_text()
    table = re.findall(r"^\$b\^\{-(.*?)\}\$ & ([\d.]+) & ([\d.]+)", tex, re.MULTILINE)
    with (ROOT / "scripts/transition.txt").open() as data:
        next(data)
        rows = list(csv.DictReader(data))
    expected = []
    for row in rows:
        b = int(row["b"])
        matches = [
            p
            for p in ("1", "1/2", "1/4", "1/8")
            if f"{b ** -float(Fraction(p)):.7f}" == row["rho"]
        ]
        require(len(matches) == 1, f"Unknown coupling {row}")
        power = matches[0]
        rho = b ** -float(Fraction(power))
        alpha = rho / (1 + rho)
        main = (
            NormalDist().cdf(math.sqrt(2 * b / 3) * rho * alpha)
            - (1 - alpha / 2) ** b / 2
        )
        require(
            f"{main:.6f}" == row["asymptotic_expression"],
            f"Equation (5.1) mismatch {row}",
        )
        if b == 8192:
            expected.append((power, row["observed"], row["asymptotic_expression"]))
    require(
        expected and table == expected,
        "Transition table disagrees with scripts/transition.txt",
    )


if __name__ == "__main__":
    manuscript(interface())
    transitions()
    print("Statement, documentation and transition checks passed.")
