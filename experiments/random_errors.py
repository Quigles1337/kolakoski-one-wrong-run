"""Section 6. Exact word frequencies in the random-error model for {1, 2}, from the recursion in
Yu's preprint of 4 December 2026, and what they say about digits d apart."""
from fractions import Fraction
from functools import lru_cache
from itertools import product


@lru_cache(None)
def frequency(word):
    d = len(word)
    if d == 1:
        return Fraction(1, 2)
    total = Fraction(0)
    for first in (1, 2):
        for lengths in product((1, 2), repeat=d - 1):
            spelled, c = [], first
            for r in lengths:
                spelled += [c] * r
                c = 3 - c
            spelled.append(c)
            hits = sum(tuple(spelled[s:s + d]) == word for s in range(lengths[0]))
            if hits:
                total += hits * frequency(lengths)
    return total / 3                                        # the average digit is 3/2, and each start has weight 1/2


for d in (1, 2, 3, 4, 5, 6, 9):
    agree = sum(frequency(w) for w in product((1, 2), repeat=d + 1) if w[0] == w[-1])
    print(f"digits {d} apart agree with frequency {agree} = {100 * float(agree):.1f}%")
