"""An independent check of Theorems 1 to 3 on small cases. It shares no code with the other
scripts: everything here is written straight from the definitions in Section 2."""
from math import gcd


def neg(x, m, n):
    return m + n - x


def W(c, w, m, n):
    out = []
    for length in w:
        out += [c] * length
        c = neg(c, m, n)
    return out


def written(m, n, i, wrong):
    """The text after i runs."""
    t = []
    for j in range(1, i + 1):
        digit = m if j % 2 else n
        length = t[j - 1] if j <= len(t) else digit
        if wrong and j == i:
            length = neg(length, m, n)
        t += [digit] * length
    return t


def generations(t, i, last, m, n):
    gen, read = [t[i:]], i
    for _ in range(last):
        first = n if read % 2 else m
        gen.append(W(first, gen[-1], m, n))
        read += len(gen[-2])
    return gen


def descendants_end(gen):
    """For u = 0, 1, ...: where the descendants of the first u digits of generation 2 end in generation 4."""
    in3, in4 = [0], [0]
    for x in gen[2]:
        in3.append(in3[-1] + x)
    for x in gen[3]:
        in4.append(in4[-1] + x)
    return [in4[p] for p in in3]


checks = {"Theorem 1": 0, "Theorem 2": 0, "Theorem 3": 0, "odd digit": 0}
failures = []
for m in range(1, 7):
    for n in range(m + 1, 8):
        small = m + n <= 7
        for i in range(3, 41 if small else 16):
            if not small and i > 6 and (m + n) % 2:
                continue                                    # generation 4 gets too long
            right, wrong = written(m, n, i, False), written(m, n, i, True)
            short, long = sorted((right, wrong), key=len)
            last = 4 if small or (m + n) % 2 else 3
            A, B = generations(short, i, last, m, n), generations(long, i, last, m, n)
            a = m if i % 2 else n
            ok = B[0] == A[0] + [a] * (n - m)
            if (m + n) % 2 == 0:
                patch = B[0][len(A[0]):]
                for k in range(1, last + 1):
                    ok &= B[k][:len(A[k])] == A[k]
                    after = B[k][len(A[k]):]
                    ok &= after in (W(m, patch, m, n), W(n, patch, m, n))
                    patch = after
                checks["Theorem 1"] += 1
            else:
                ok &= B[1][:len(A[1])] == A[1]
                ok &= B[2][:len(A[2])] == [neg(x, m, n) for x in A[2]]
                checks["Theorem 2"] += 1
                slip = [y - x for x, y in zip(descendants_end(A), descendants_end(B))]
                steps = {y - x for x, y in zip(slip, slip[1:])}
                if a % 2 == 0:
                    ok &= all(x % (m + n) == 0 for x in slip) and steps <= {0, n*n - m*m, m*m - n*n}
                    checks["Theorem 3"] += 1
                elif gcd(m, n) == 1:
                    ok &= all(x % (m + n) for x in steps) and {abs(x) for x in steps} <= {m*(n - m), n*(n - m)}
                    checks["odd digit"] += 1
            if not ok:
                failures.append((m, n, i))
print("cases checked:", checks)
print("failures:", failures or "none")
