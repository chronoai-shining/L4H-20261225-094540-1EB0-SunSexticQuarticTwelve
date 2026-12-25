import argparse
from math import isqrt
from pathlib import Path

TRIPLES = (
    (1, 7, 64), (1, 11, 12), (1, 11, 60), (2, 1, 25), (2, 1, 65), (2, 11, 4),
    (2, 11, 20), (2, 11, 60), (4, 2, 9), (4, 7, 64), (5, 11, 60), (6, 1, 10),
)


def rows_for(a, b, m, limit):
    n_y = isqrt(limit) + 1
    squares = sum(1 << (y * y) for y in range(n_y))
    missing = (1 << (limit + 1)) - 1
    left = 0
    n_x = 0
    while a * n_x**6 <= limit:
        left |= squares << (a * n_x**6)
        n_x += 1
    left &= missing

    rows = []
    for z in range(isqrt(isqrt(m * limit // b)) + 1):
        quartic = b * z**4
        max_w = isqrt(m * limit - quartic)
        for residue in range(m):
            if (quartic + residue**2) % m:
                continue
            for w in range(residue, max_w + 1, m):
                newly_covered = missing & (left << ((quartic + w**2) // m))
                if newly_covered:
                    rows.append((z, w))
                    missing ^= newly_covered
                    if not missing:
                        return n_x, n_y, rows
    least_gap = (missing & -missing).bit_length() - 1
    raise ValueError(f"no representation found for {least_gap} with {(a, b, m)}")


def make_lean_module(index, triple, limit):
    a, b, m = triple
    n_x, n_y, rows = rows_for(a, b, m, limit)
    sections = ["import TwelveFiniteVerifier", "", "namespace SunTwelveFinite", ""]
    chunk_names = []
    for start in range(0, len(rows), 120):
        chunk = f"rows_{index}_{start}"
        chunk_names.append(chunk)
        sections.append(f"private def {chunk} : List (ℕ × ℕ) :=")
        data = rows[start:start + 120]
        for j in range(0, len(data), 6):
            items = ", ".join(f"({z}, {w})" for z,w in data[j:j + 6])
            opening = "  [" if j == 0 else "   "
            closing = "]" if j + 6 >= len(data) else ","
            sections.append(opening + items + closing)
        sections.append("")
    joined = " ++ ".join(chunk_names)
    sections.extend([
        f"theorem case{index} : ∀ n ≤ {limit}, Represents {a} {b} {m} n := by",
        "  intro n hn",
        f"  exact certify {a} {b} {m} {n_x} {n_y} {limit + 1}",
        f"    ({joined}) (by decide +kernel) n (by omega)",
        "",
        "end SunTwelveFinite",
        "",
    ])
    print(f"{index:02} {triple} certified inputs 0..{limit}, retained pairs {len(rows)}", flush=True)
    return "\n".join(sections)


def main():
    parser = argparse.ArgumentParser(description="Generate candidate witnesses for the Lean verifier.")
    parser.add_argument("limit", type=int)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    if args.limit < 0:
        parser.error("limit must be nonnegative")
    args.directory.mkdir(parents=True, exist_ok=True)
    for index, triple in enumerate(TRIPLES):
        path = args.directory / f"TwelveFinite{index:02}.lean"
        path.write_text(make_lean_module(index, triple, args.limit), encoding="utf-8")


if __name__ == "__main__":
    main()
