"""Section 5, K(1, 2). After an error in a run of 2s the original comes back in generation 4.
Also writes the data behind Figure 2 to paper/figures/bump.csv."""
import csv
from pathlib import Path
import numpy as np
from kolakoski import text, best_agreement

FIGURES = Path(__file__).resolve().parent.parent / "paper" / "figures"
G = 1.5                                                     # generation k fills G^k * i to G^(k+1) * i
DIGIT = {0: "2s", 1: "1s"}                                  # even-numbered runs are runs of 2s


def score(altered, original, start, window=8000, reach=4000):
    return best_agreement(altered, original, 1, 2, start, window, reach)


# Figure 2: 120 random errors, 12 windows per generation
rng = np.random.default_rng(11)
positions = [G ** ((q + .5) / 12) for q in range(84)]
original = text(1, 2, int(17.2 * 900_000) + 20_000)
curves = {0: [], 1: []}
for i in rng.integers(500_000, 900_000, 120):
    i = int(i)
    altered = text(1, 2, int(17.2 * i) + 20_000, wrong=i)
    curves[i % 2].append([score(altered, original, int(x * i)) for x in positions])
curves = {k: np.array(v) for k, v in curves.items()}
with open(FIGURES / "bump.csv", "w", newline="") as f:
    out = csv.writer(f, lineterminator="\n")
    out.writerow(["position_over_i", "generation"] + [f"{d}_{q}" for d in ("twos", "ones") for q in ("mean", "min", "max")])
    for j, x in enumerate(positions):
        row = [round(float(v), 2) for k in (0, 1) for v in (curves[k][:, j].mean(), curves[k][:, j].min(), curves[k][:, j].max())]
        out.writerow([round(x, 4), j // 12] + row)
print(f"Figure 2: {len(curves[0])} errors in runs of 2s, {len(curves[1])} in runs of 1s")
for k in (0, 1):
    by_gen = [curves[k][:, 12 * g + 2:12 * g + 10].mean() for g in range(7)]
    print(f"  runs of {DIGIT[k]}: mean best agreement in generations 0 to 6: " + "  ".join(f"{v:.1f}%" for v in by_gen))

# Does it ever come back again? One window in every generation up to the 11th
original = text(1, 2, int(135 * 40_000) + 20_000)
later = {0: [], 1: []}
for i in rng.integers(30_000, 40_000, 80):
    i = int(i)
    altered = text(1, 2, int(135 * i) + 20_000, wrong=i)
    later[i % 2].append([score(altered, original, int(G ** (g + .5) * i)) for g in range(4, 12)])
for k in (0, 1):
    print(f"Later generations, runs of {DIGIT[k]} ({len(later[k])} errors), generations 4 to 11: "
          + "  ".join(f"{v:.1f}%" for v in np.mean(later[k], 0)))

# 400 random errors, one window each in generation 4
rng = np.random.default_rng(7)
original = text(1, 2, 9_000_000)
found = {0: [], 1: []}
for i in rng.integers(400_000, 1_200_000, 400):
    i = int(i)
    altered = text(1, 2, int(6.3 * i) + 9000, wrong=i)
    found[i % 2].append(score(altered, original, int(6.2 * i)))
print(f"400 errors at 6.2 i: runs of 2s (n = {len(found[0])}) at least {min(found[0]):.2f}%, mean {np.mean(found[0]):.1f}%;"
      f"  runs of 1s (n = {len(found[1])}) at most {max(found[1]):.2f}%, mean {np.mean(found[1]):.1f}%")

# How the height depends on the window
rng = np.random.default_rng(2027)
original = text(1, 2, 20_000_000)
for window in (500, 2000, 8000, 32_000, 128_000, 512_000):
    found = {0: [], 1: []}
    for i in rng.integers(1_000_000, 2_200_000, 60):
        i = int(i)
        altered = text(1, 2, int(6.0 * i) + window + 10, wrong=i)
        found[i % 2].append(score(altered, original, int(5.9 * i), window))
    print(f"Window of {window:>7,} digits: runs of 2s {np.mean(found[0]):.1f}% (n = {len(found[0])}),"
          f" runs of 1s {np.mean(found[1]):.1f}% (n = {len(found[1])})")

# The rhythm of 3, and the average digit
t = text(1, 2, 50_000_000)
print("Digits d apart that agree: " + "  ".join(f"d = {d}: {100 * np.mean(t[:-d] == t[d:]):.1f}%" for d in (1, 2, 3, 4, 5, 6, 9)))
print(f"Average digit of K(1, 2), first 50 million digits: {t.mean(dtype=np.float64):.5f}")
