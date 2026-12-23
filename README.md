# One wrong run

*How a single error travels through a Kolakoski sequence*

[![verify](https://github.com/Quigles1337/kolakoski-one-wrong-run/actions/workflows/verify.yml/badge.svg)](https://github.com/Quigles1337/kolakoski-one-wrong-run/actions/workflows/verify.yml)

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="paper/figures/butterfly_dark.svg">
    <img src="paper/figures/butterfly_light.svg" width="760" alt="Two walks that are exact mirror images of each other, shaped like the wings of a butterfly">
  </picture>
</p>

<p align="center"><sub>Blue is the original text, red the text after one wrong run, both drawn as a walk that turns left at every 1 and right at every 2.<br>Two generations after the error they are exact mirror images. That is Theorem 2.</sub></p>

**[Read the paper (PDF, 8 pages)](paper/one-wrong-run.pdf)**

The Kolakoski sequence 1 2 2 1 1 2 1 2 2 1 … describes itself: its digits are the lengths of its own runs. We give one run the wrong length, let every later run follow the rule, and track the damage. The same rule works for any two digits.

The text grows in generations, each one described by the one before it. The four results below are Theorems 1 to 4 in the paper.

1. **Both digits odd, or both even:** the damage never spreads. The original survives word for word, with one patch inserted per generation.
2. **One odd, one even:** two generations later, the text is the exact negative of the original.
3. **If the wrong run was in the even digit,** the text falls back into step two generations after that. For 1 and 2 you can see it: the original returns at about 78% agreement, then disappears again. We call this the bump.
4. **If every run of the {1, 2} text is wrong with the same probability,** independently and strictly between 0 and 1, then with probability 1 half of the digits are 1s in the long run.

## What is new and what is not

Theorem 3 and the bump are new, as far as we can tell. Theorems 1 and 2 are probably known to specialists. The random-error model in Theorem 4 is Yi Yu's ([1 December](https://zenodo.org/records/24702416) and [4 December 2026](https://zenodo.org/records/24805727)). What we add there is the fixed error rate and the machine-checked proof. Section 8 of the paper says what we searched and what we did not.

## Check the proofs

| Statement | Lean 4 | Coq |
| --- | --- | --- |
| Theorem 1 | [`heals`, `one_lie_heals`](proofs/OneLie.lean) | [`heals`](proofs/one_lie.v) |
| Theorem 2 | [`echo`, `negative`](proofs/OneLie.lean) | [`echo`, `negative`](proofs/one_lie.v) |
| Theorem 3 | [`ghost`](proofs/OneLie.lean) | [`ghost`](proofs/one_lie.v) |
| Theorem 4 | [`balanced`, `balanced_coins`](proofs/RandomLiar.lean) | not done |

With [elan](https://github.com/leanprover/elan) installed:

```bash
cd proofs
lean OneLie.lean        # Theorems 1 to 3, no Mathlib needed
lake exe cache get      # download compiled Mathlib
lake build              # all four theorems
```

With Coq 8.18, `coqc one_lie.v` checks Theorems 1 to 3 again. Each file ends by printing the axioms its theorems use: only the standard ones in Lean, and none in Coq. GitHub repeats all of this on every push.

## Re-run the measurements

You need Python 3 and NumPy.

```bash
cd experiments
python3 from_the_definitions.py
```

| Script | What it does | Paper | Time |
| --- | --- | --- | --- |
| [`from_the_definitions.py`](experiments/from_the_definitions.py) | Theorems 1 to 3 on small cases, sharing no code with the rest | Sections 3 and 4 | 1 s |
| [`same_parity.py`](experiments/same_parity.py) | Theorem 1 on whole texts of 20 million digits | Section 3 | 30 s |
| [`opposite_parity.py`](experiments/opposite_parity.py) | Theorems 2 and 3 on 360 random errors | Section 4 | 10 s |
| [`butterfly.py`](experiments/butterfly.py) | The picture above | Figure 1 | 1 s |
| [`bump.py`](experiments/bump.py) | The return of the original in {1, 2} | Figure 3 | 40 s |
| [`other_digits.py`](experiments/other_digits.py) | Other pairs of digits, the rhythm and the drift | Table 1 | 60 s |
| [`random_errors.py`](experiments/random_errors.py) | Exact word frequencies from Yu's recursion | Section 6 | 1 s |

The random errors are seeded, so you should get the numbers in [`experiments/results`](experiments/results). To rebuild the PDF, run `latexmk -pdf one-wrong-run.tex` in `paper` with a full TeX Live.

## How it was made

The experiments, proofs, formal proofs and text were produced by Claude Opus 5.6, an AI model made by Anthropic, on 22 December 2026, in a conversation with Alexander David Zalewski. No mathematician has refereed the paper.
