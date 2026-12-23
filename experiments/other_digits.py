"""Section 5, other digits: the table, the rhythm at multiples of m + n, and the drift."""
import numpy as np
from kolakoski import text, run_ends, signs, best_agreement

TABLE = [(1, 2), (2, 3), (3, 4), (4, 5), (1, 4), (2, 5), (1, 6), (2, 7)]
NEIGHBOURS = [(1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (10, 11), (20, 21), (40, 41)]
OTHERS = [(1, 4), (2, 5), (3, 6), (1, 6), (2, 7), (1, 8), (4, 7), (10, 13), (20, 23), (40, 43), (10, 15)]


def rhythm(m, n, N=20_000_000):
    """Average correlation between digits at the first 40 multiples of m + n."""
    k = signs(text(m, n, N), m, n)
    return np.mean([np.dot(k[:-d], k[d:]) / len(k) for d in range(m + n, 40 * (m + n) + 1, m + n)])


print("Best agreement in generation 4, 60 random errors per pair, windows of 1,000 (m + n)^2 digits")
rng, longest = np.random.default_rng(99), 36_000_000
for m, n in TABLE:
    g, reach = (m + n) / 2, 12_000
    window = 1000 * (m + n) ** 2
    original = text(m, n, longest + window + reach + 10)
    top = int((longest - window - reach - 10) / (1.05 * g ** 4.75))
    found = {0: [], 1: []}
    for i in rng.integers(int(.7 * top), top, 60):
        i = int(i)
        altered = text(m, n, int(i * g ** 4.6) + window + 10, wrong=i)
        found[(m if i % 2 else n) % 2].append(best_agreement(altered, original, m, n, int(i * g ** 4.3), window, reach))
    print(f"  {{{m}, {n}}}  rhythm {rhythm(m, n):.2f}   even digit {np.mean(found[0]):.0f}% (n = {len(found[0])})"
          f"   odd digit {np.mean(found[1]):.0f}% (n = {len(found[1])})")

print("Rhythm at multiples of m + n")
for name, pairs in (("neighbours", NEIGHBOURS), ("others", OTHERS)):
    print(f"  {name}: " + "  ".join(f"{{{m}, {n}}} {rhythm(m, n):.2f}" for m, n in pairs))

print("Drift: typical distance from a steady beat of m + n digits, within stretches of 80 beats, in beats")
for m, n in NEIGHBOURS + OTHERS + [(4, 9), (40, 45)]:
    ends = run_ends(text(m, n, 20_000_000), m, n)[2::2]     # one beat is two runs
    ahead = ends / (m + n) - np.arange(1, len(ends) + 1)
    ahead = ahead[:len(ahead) // 80 * 80].reshape(-1, 80)
    drift = np.sqrt(np.mean((ahead - ahead.mean(1, keepdims=True)) ** 2))
    print(f"  {{{m}, {n}}}  {drift:.2f} beats,  {drift / (n - m):.3f} per unit of n - m")
