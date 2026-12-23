"""Section 4. Digits of different parity: Theorems 2 and 3, and the remark on errors in the
odd digit, on 40 random errors per pair."""
import numpy as np
from math import gcd
from kolakoski import text, run_ends

PAIRS = [(1, 2), (2, 3), (3, 4), (4, 5), (1, 4), (2, 5), (1, 6), (2, 7), (3, 6)]
rng = np.random.default_rng(2026)


def generations(t, i, m, n, wrong):
    """Where generations 0, 1, ..., 4 of the text t start, and its run ends."""
    end = run_ends(t, m, n, wrong)
    start = [i]
    for _ in range(4):
        start.append(int(end[start[-1]]))
    return start, end


for m, n in PAIRS:
    s, g = m + n, (m + n) / 2
    top = int(6e6 / g ** 5.2)
    copy = negative = in_step = True
    steps = {0: set(), 1: set()}
    count = {0: 0, 1: 0}
    for i in rng.integers(int(.6 * top), top, 40):
        i = int(i)
        a = m if i % 2 else n                               # the digit of run i
        size = int(i * g ** 4.3) + 1000                     # enough to hold generations 0 to 3
        original, altered = text(m, n, size), text(m, n, size, wrong=i)
        two = [(original, *generations(original, i, m, n, 0)), (altered, *generations(altered, i, m, n, i))]
        (A, a_start, a_end), (B, b_start, b_end) = two if original[i - 1] == m else two[::-1]
        gen = lambda t, start, k: t[start[k]:start[k + 1]]
        A1, B1, A2, B2 = gen(A, a_start, 1), gen(B, b_start, 1), gen(A, a_start, 2), gen(B, b_start, 2)
        copy &= np.array_equal(B1[:len(A1)], A1)            # Theorem 2, first claim
        negative &= np.array_equal(B2[:len(A2)], s - A2)    # Theorem 2, second claim
        # Theorem 3: where do the descendants of the first u digits of generation 2 end in generation 4?
        u = np.arange(len(A2) + 1)
        in_a = a_end[a_end[a_start[2] + u]] - a_start[4]
        in_b = b_end[b_end[b_start[2] + u]] - b_start[4]
        slip = in_b - in_a
        if a % 2 == 0:
            in_step &= not np.any(slip % s)
        steps[a % 2] |= set(np.unique(np.diff(slip)).tolist())
        count[a % 2] += 1
    print(f"{{{m}, {n}}}: generation 1 copied: {copy}; generation 2 exact negative: {negative}")
    print(f"        even digit ({count[0]} errors): slip always a multiple of {s}: {in_step}; steps {sorted(steps[0])}")
    never = not any(x % s == 0 for x in steps[1])
    print(f"        odd digit  ({count[1]} errors): steps {sorted(steps[1])}, "
          + (f"never a multiple of {s}: {never}" if gcd(m, n) == 1 else f"(m and n share the factor {gcd(m, n)})"))
