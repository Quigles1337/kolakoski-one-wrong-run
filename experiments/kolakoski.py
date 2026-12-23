"""Kolakoski-type texts on two digits, with one run given the wrong length.

A text on the digits m < n is written run by run. Odd-numbered runs use m, even-numbered
runs use n, and run j is as long as digit number j says. `text(m, n, N)` returns the first
N digits of K(m, n). `text(m, n, N, wrong=i)` gives run i the other length and lets every
later run follow the rule.
"""
import numpy as np


def text(m, n, N, wrong=0):
    """First N digits of K(m, n), as int8. If wrong > 0, that run gets the wrong length."""
    # The start, digit by digit: here a run may have to read the digit it is writing itself.
    t, runs = [], 0
    while runs < 4 or runs >= len(t):
        runs += 1
        digit = m if runs % 2 else n
        length = t[runs - 1] if runs <= len(t) else digit
        t += [digit] * (m + n - length if runs == wrong else length)
    parts, total = [np.array(t, np.int8)], len(t)
    # From here on, whole generations: the unread digits are the lengths of the next runs.
    unread = parts[0][runs:]
    while total < N:
        lengths = unread
        if runs < wrong <= runs + len(lengths):
            lengths = lengths.copy()
            lengths[wrong - runs - 1] = m + n - lengths[wrong - runs - 1]
        digits = np.empty(len(lengths), np.int8)
        digits[0::2], digits[1::2] = (n, m) if runs % 2 else (m, n)
        runs += len(lengths)
        unread = np.repeat(digits, lengths)
        parts.append(unread)
        total += len(unread)
    return np.concatenate(parts)[:N]


def run_ends(t, m, n, wrong=0):
    """E[j] = position where run j ends, for the text t (E[0] = 0)."""
    lengths = t.astype(np.int64)
    if wrong:
        lengths[wrong - 1] = m + n - lengths[wrong - 1]
    return np.concatenate(([0], np.cumsum(lengths)))


def signs(t, m, n):
    """The digits as -1 (for m) and +1 (for n)."""
    return ((2.0 * t - (m + n)) / (n - m)).astype(np.float32)


def best_agreement(altered, original, m, n, start, window, reach):
    """Slide altered[start : start+window] along the original, up to `reach` digits each way.

    Returns the best share of equal digits in percent. An exact negative counts as 100%.
    """
    w = signs(altered[start:start + window], m, n)
    lo = max(0, start - reach)
    o = signs(original[lo:start + window + reach], m, n)
    size = 1 << int(np.ceil(np.log2(len(o) + window)))
    c = np.fft.irfft(np.fft.rfft(o, size) * np.conj(np.fft.rfft(w, size)), size)
    return 50 * (1 + np.abs(c[:len(o) - window + 1] / window).max())
