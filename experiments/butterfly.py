"""Figure 1. Generation 2 after one wrong run, drawn as a walk: one step per digit, turning 108
degrees left at every 1 and 108 degrees right at every 2. Theorem 2 says the two texts are exact
negatives of each other there, so the two walks are exact mirror images.

Each walk is computed from its own text. Writes the walks (for the paper) and two SVG
versions (for the README) to paper/figures."""
from pathlib import Path
import numpy as np
from kolakoski import text, run_ends

FIGURES = Path(__file__).resolve().parent.parent / "paper" / "figures"
WRONG, TURN = 1343, 108


def generation_2(t, wrong):
    end = run_ends(t, 1, 2, wrong)
    start = int(end[end[WRONG]])
    return t[start:int(end[start])]


def walk(digits):
    heading = np.deg2rad(90 + TURN * np.cumsum(np.where(digits == 1, 1, -1)))
    steps = np.column_stack((np.cos(heading), np.sin(heading)))
    return np.vstack(([0, 0], np.cumsum(steps, axis=0)))


size = 5 * WRONG
original = generation_2(text(1, 2, size), 0)
altered = generation_2(text(1, 2, size, wrong=WRONG), WRONG)
patch = abs(len(original) - len(altered))
length = min(len(original), len(altered))
original, altered = original[:length], altered[:length]
left, right = walk(original), walk(altered)
print(f"Run {WRONG} wrong: generation 2 has {length:,} digits, plus a patch of {patch}")
print(f"  exact negatives: {np.array_equal(altered, 3 - original)};"
      f"  largest distance from a perfect mirror image: {np.abs(left * [-1, 1] - right).max():.1e} steps")

for name, points in (("original", left), ("altered", right)):
    np.savetxt(FIGURES / f"butterfly_{name}.dat", points, fmt="%.3f")

scale, pad = 10, 12
low, high = np.vstack((left, right)).min(0), np.vstack((left, right)).max(0)
width, height = (high - low) * scale + 2 * pad
for theme, colours in (("light", ("#234f9c", "#cf3f24")), ("dark", ("#6f9fea", "#f0694a"))):
    paths = ""
    for points, colour in zip((left, right), colours):
        x = (points[:, 0] - low[0]) * scale + pad
        y = (high[1] - points[:, 1]) * scale + pad
        d = "M" + "L".join(f"{a:.1f} {b:.1f}" for a, b in zip(x, y))
        paths += f'<path d="{d}" stroke="{colour}"/>\n'
    with open(FIGURES / f"butterfly_{theme}.svg", "w") as f:
        f.write(f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width:.0f} {height:.0f}" '
                f'fill="none" stroke-width="1.5" stroke-linejoin="round" stroke-linecap="round">\n{paths}</svg>\n')
