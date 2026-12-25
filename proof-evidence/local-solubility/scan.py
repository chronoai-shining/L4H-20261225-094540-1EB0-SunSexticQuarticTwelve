import argparse
from math import isqrt

TRIPLES = (
    (1, 7, 64), (1, 11, 12), (1, 11, 60), (2, 1, 25), (2, 1, 65), (2, 11, 4),
    (2, 11, 20), (2, 11, 60), (4, 2, 9), (4, 7, 64), (5, 11, 60), (6, 1, 10),
)


def quotient_mask(b, m, limit):
    values = bytearray(limit // 8 + 1)
    z = 0
    while b * z**4 <= m * limit:
        quartic = b * z**4
        max_w = isqrt(m * limit - quartic)
        for residue in range(m):
            if (quartic + residue**2) % m:
                continue
            for w in range(residue, max_w + 1, m):
                value = (quartic + w**2) // m
                values[value // 8] |= 1 << (value % 8)
        z += 1
    return int.from_bytes(values, "little")


def first_gap(a, b, m, limit):
    quotients = quotient_mask(b, m, limit)
    represented = 0
    x = 0
    while a * x**6 <= limit:
        sextic = a * x**6
        for y in range(isqrt(limit - sextic) + 1):
            represented |= quotients << (sextic + y**2)
        x += 1
    missing = ((1 << (limit + 1)) - 1) & ~represented
    return (missing & -missing).bit_length() - 1 if missing else None


def main():
    parser = argparse.ArgumentParser(description="Check exact sextic–quartic representations.")
    parser.add_argument("limit", type=int)
    args = parser.parse_args()
    if args.limit < 0:
        parser.error("limit must be nonnegative")
    for a, b, m in TRIPLES:
        print((a, b, m), "first missing:", first_gap(a, b, m, args.limit))


if __name__ == "__main__":
    main()
