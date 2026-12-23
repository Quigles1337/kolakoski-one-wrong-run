"""Section 3. Digits of the same parity: the long text is the short text plus one patch
per generation (Theorem 1). Compares whole texts, digit by digit."""
import numpy as np
from kolakoski import text, run_ends

N = 20_000_000
PAIRS = [(1, 3), (2, 4), (3, 5), (1, 5), (2, 6), (1, 7), (3, 7), (4, 6)]
ERRORS = [*range(1000, 1012), 2500, 2501, 40001, 40002]


def described_by(first_digit, lengths, m, n):
    """W(c, w): the text spelled by runs of the given lengths, starting with the digit c."""
    digits = np.where(np.arange(len(lengths)) % 2 == 0, first_digit, m + n - first_digit)
    return np.repeat(digits.astype(np.int8), lengths)


for m, n in PAIRS:
    original = text(m, n, N)
    all_equal, share = True, {}
    for i in ERRORS:
        altered = text(m, n, N, wrong=i)
        longer = original[i - 1] == m                       # did the error make run i longer?
        short, long = (original, altered) if longer else (altered, original)
        end = run_ends(short, m, n, wrong=0 if longer else i)
        patch = np.full(n - m, m if i % 2 else n, np.int8)  # P(0)
        cut, pieces, added = int(end[i]), [short[:end[i]]], []
        while sum(map(len, pieces)) < N:
            pieces.append(patch)
            added.append(len(patch))
            patch = described_by(n if cut % 2 else m, patch, m, n)   # P(k+1), read from P(k)
            next_cut = int(end[cut]) if cut < len(end) else N
            pieces.append(short[cut:next_cut])
            cut = next_cut
        all_equal &= np.array_equal(np.concatenate(pieces)[:N], long)
        share[i] = (len(added), 100 * sum(added) / N)
    print(f"{{{m}, {n}}}: {len(ERRORS)} errors, all {N:,} digits as the theorem says: {all_equal}."
          f"  i = 1,000: {share[1000][0]} patches, {share[1000][1]:.2f}% of the text")
