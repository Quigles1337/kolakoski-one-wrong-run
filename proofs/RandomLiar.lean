/-
The random liar is balanced
===========================

A text of 1s and 2s that lists its own run lengths describes itself. Told honestly it
is the Kolakoski sequence 1 2 2 1 1 2 1 2 2 1 ..., and nobody knows whether half of
its digits are 1s. Here every run gets the wrong length with chance `p`, independently.

* `balanced`         For every `p` strictly between 0 and 1, with probability 1, exactly
                     half of the digits are 1s in the long run.
* `balanced_coins`   The same for a concrete row of independent coin flips.

How the proof goes:

1. The imbalance between 1s and 2s comes down to a sum of signs `t m`, which say
   whether the run count and the digit count are in or out of step (`two_mul_sum_a`,
   `two_mul_sum_σa`).
2. Every coin keeps or flips that sign (`t_succ`), so looking `h` runs ahead costs a
   factor `|1 - 2p| ^ h` (`G_step`). That goes to 0, so the signs cancel out
   (`sum_t_small`).
3. This needs one fact about chance: with probability 1, no betting system that only
   looks back wins anything in the long run (`fair_game`).

The honest text is the case `p = 0`. There `|1 - 2p| = 1`, nothing shrinks, and this
proof says nothing.

Checked with Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
-/

import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Finset

namespace RandomLiar

/-! ## The text -/

/-- The digit that run number `j` is written in, counting from 0: 1, 2, 1, 2, ... -/
def turn (j : ℕ) : ℕ := if j % 2 = 0 then 1 else 2

/-- The text after `j` runs. Run `j` should be as long as digit number `j` says.
(If that digit isn't written yet, it is the first digit of run `j` itself.)
When `lie j` is true, the run gets the other length instead. -/
def text (lie : ℕ → Bool) : ℕ → List ℕ
  | 0 => []
  | j + 1 =>
    text lie j ++ List.replicate
      (if lie j then 3 - (text lie j).getD j (turn j) else (text lie j).getD j (turn j))
      (turn j)

/-- Digit number `k` of the endless text. -/
def digit (lie : ℕ → Bool) (k : ℕ) : ℕ := (text lie (k + 1)).getD k 0

/-- What the text says about the length of run `j`. -/
def said (lie : ℕ → Bool) (j : ℕ) : ℕ := (text lie j).getD j (turn j)

/-- The length run `j` actually gets. -/
def runLen (lie : ℕ → Bool) (j : ℕ) : ℕ := if lie j then 3 - said lie j else said lie j

variable (lie : ℕ → Bool)

theorem text_succ (j : ℕ) :
    text lie (j + 1) = text lie j ++ List.replicate (runLen lie j) (turn j) := rfl

theorem turn_cases (j : ℕ) : turn j = 1 ∨ turn j = 2 := by
  unfold turn; split <;> simp

theorem getD_lt {l : List ℕ} {k : ℕ} (d : ℕ) (h : k < l.length) : l.getD k d = l[k] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem getD_ge {l : List ℕ} {k : ℕ} (d : ℕ) (h : l.length ≤ k) : l.getD k d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem mem_text {j d : ℕ} (h : d ∈ text lie j) : d = 1 ∨ d = 2 := by
  induction j with
  | zero => simp [text] at h
  | succ j ih =>
    rw [text_succ, List.mem_append] at h
    rcases h with h | h
    · exact ih h
    · rw [List.eq_of_mem_replicate h]; exact turn_cases j

theorem said_cases (j : ℕ) : said lie j = 1 ∨ said lie j = 2 := by
  unfold said
  rcases lt_or_ge j (text lie j).length with h | h
  · rw [getD_lt _ h]; exact mem_text lie (List.getElem_mem h)
  · rw [getD_ge _ h]; exact turn_cases j

theorem runLen_cases (j : ℕ) : runLen lie j = 1 ∨ runLen lie j = 2 := by
  unfold runLen
  rcases said_cases lie j with h | h <;> rw [h] <;> split <;> simp

theorem length_succ (j : ℕ) :
    (text lie (j + 1)).length = (text lie j).length + runLen lie j := by
  rw [text_succ, List.length_append, List.length_replicate]

theorem le_length (j : ℕ) : j ≤ (text lie j).length := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih => rw [length_succ]; rcases runLen_cases lie j with h | h <;> omega

theorem text_prefix {i j : ℕ} (h : i ≤ j) : text lie i <+: text lie j := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ j _ ih => exact ih.trans (by rw [text_succ]; exact List.prefix_append _ _)

theorem getD_of_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {k : ℕ} (hk : k < l₁.length)
    (d₁ d₂ : ℕ) : l₂.getD k d₂ = l₁.getD k d₁ := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hk, getD_lt _ hk, getD_lt _ hk]

/-- Once a digit is written it never changes. -/
theorem getD_eq_digit {j k : ℕ} (h : k < (text lie j).length) (d : ℕ) :
    (text lie j).getD k d = digit lie k := by
  have hk : k < (text lie (k + 1)).length := le_length lie (k + 1)
  rcases le_total j (k + 1) with hj | hj
  · exact (getD_of_prefix (text_prefix lie hj) h _ _).symm
  · exact getD_of_prefix (text_prefix lie hj) hk _ _

theorem digit_in_run {j k : ℕ} (h₁ : (text lie j).length ≤ k)
    (h₂ : k < (text lie (j + 1)).length) : digit lie k = turn j := by
  rw [← getD_eq_digit lie h₂ 0, text_succ, List.getD_append_right _ _ _ _ h₁]
  apply List.getD_replicate
  rw [length_succ] at h₂
  omega

theorem said_eq_digit (j : ℕ) : said lie j = digit lie j := by
  rcases lt_or_ge j (text lie j).length with h | h
  · exact getD_eq_digit lie h _
  · have hj : (text lie j).length = j := le_antisymm h (le_length lie j)
    unfold said
    rw [getD_ge _ h]
    refine (digit_in_run lie h ?_).symm
    rw [length_succ, hj]
    rcases runLen_cases lie j with h' | h' <;> omega

theorem digit_cases (k : ℕ) : digit lie k = 1 ∨ digit lie k = 2 :=
  said_eq_digit lie k ▸ said_cases lie k

/-! ## Signs -/

/-- Digit `k` as a sign: 1 becomes -1 and 2 becomes +1. -/
noncomputable def a (k : ℕ) : ℝ := 2 * (digit lie k : ℝ) - 3

/-- The digit of run `j` as a sign. -/
noncomputable def σ (j : ℕ) : ℝ := 2 * (turn j : ℝ) - 3

/-- The coin for run `j`: -1 for a lie, +1 for the truth. -/
noncomputable def e (j : ℕ) : ℝ := if lie j then -1 else 1

theorem a_cases (k : ℕ) : a lie k = 1 ∨ a lie k = -1 := by
  unfold a
  rcases digit_cases lie k with h | h <;> rw [h] <;> norm_num

theorem σ_cases (j : ℕ) : σ j = 1 ∨ σ j = -1 := by
  unfold σ
  rcases turn_cases j with h | h <;> rw [h] <;> norm_num

theorem abs_a (k : ℕ) : |a lie k| = 1 := by
  rcases a_cases lie k with h | h <;> rw [h] <;> norm_num

theorem abs_σ (j : ℕ) : |σ j| = 1 := by
  rcases σ_cases j with h | h <;> rw [h] <;> norm_num

theorem σ_succ (j : ℕ) : σ (j + 1) = -σ j := by
  unfold σ turn
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · have h' : (j + 1) % 2 = 1 := by omega
    rw [h, h']; norm_num
  · have h' : (j + 1) % 2 = 0 := by omega
    rw [h, h']; norm_num

theorem sum_σ (J : ℕ) : ∑ j ∈ range J, σ j = (σ 0 - σ J) / 2 := by
  induction J with
  | zero => simp
  | succ J ih => rw [sum_range_succ, ih, σ_succ]; ring

theorem e_mul_a (j : ℕ) : e lie j * a lie j = 2 * (runLen lie j : ℝ) - 3 := by
  unfold e a runLen
  rw [said_eq_digit]
  rcases digit_cases lie j with h | h <;> cases hl : lie j <;> simp [h] <;> norm_num

theorem sum_run (f : ℕ → ℝ) (j : ℕ) :
    ∑ k ∈ range (text lie (j + 1)).length, f k
      = ∑ k ∈ range (text lie j).length, f k + f (text lie j).length
        + (if runLen lie j = 2 then f ((text lie j).length + 1) else 0) := by
  rw [length_succ]
  rcases runLen_cases lie j with h | h
  · rw [h, sum_range_succ]; simp
  · rw [h, ite_eq_left rfl, show (text lie j).length + 2 = (text lie j).length + 1 + 1 from rfl,
      sum_range_succ, sum_range_succ]

theorem a_start (j : ℕ) : a lie (text lie j).length = σ j := by
  unfold a σ
  rw [digit_in_run lie le_rfl]
  rw [length_succ]
  rcases runLen_cases lie j with h | h <;> omega

theorem a_second {j : ℕ} (h : runLen lie j = 2) : a lie ((text lie j).length + 1) = σ j := by
  unfold a σ
  rw [digit_in_run lie (Nat.le_succ _)]
  rw [length_succ]
  omega

/-- The imbalance after `J` runs, in terms of the coins. -/
theorem two_mul_sum_a (J : ℕ) :
    2 * ∑ k ∈ range (text lie J).length, a lie k
      = 3 * ∑ j ∈ range J, σ j + ∑ j ∈ range J, e lie j * (σ j * a lie j) := by
  induction J with
  | zero => simp [text]
  | succ J ih =>
    have hb := e_mul_a lie J
    have hr : e lie J * (σ J * a lie J) = σ J * (e lie J * a lie J) := by ring
    rw [sum_run, sum_range_succ, sum_range_succ, a_start, hr, hb]
    rcases runLen_cases lie J with h | h
    · rw [h]; norm_num; linarith
    · rw [ite_eq_left h, a_second lie h, h]; norm_num; linarith

/-- The hidden sign: how the run count and the digit count line up. -/
noncomputable def t (m : ℕ) : ℝ := σ m * σ (text lie m).length

theorem abs_t (m : ℕ) : |t lie m| = 1 := by
  unfold t; rw [abs_mul, abs_σ, abs_σ, one_mul]

/-- Every coin flips or keeps the hidden sign. This is what scrambles any imbalance. -/
theorem t_succ (m : ℕ) : t lie (m + 1) = -(e lie m * a lie m) * t lie m := by
  unfold t
  rw [e_mul_a, length_succ, σ_succ]
  rcases runLen_cases lie m with h | h
  · rw [h, σ_succ]; push_cast; ring
  · rw [h, show (text lie m).length + 2 = (text lie m).length + 1 + 1 from rfl,
      σ_succ, σ_succ]
    push_cast; ring

theorem two_mul_sum_σa (M : ℕ) :
    2 * ∑ k ∈ range (text lie M).length, σ k * a lie k
      = 2 * ∑ m ∈ range M, t lie m + t lie M - t lie 0 := by
  induction M with
  | zero => simp [text]
  | succ M ih =>
    have ht : t lie M = σ M * σ (text lie M).length := rfl
    rw [sum_run, sum_range_succ, t_succ, e_mul_a, a_start]
    rcases runLen_cases lie M with h | h
    · rw [h]; norm_num; linarith
    · rw [ite_eq_left h, a_second lie h, σ_succ, h]; norm_num; linarith

/-! ## Negligible quantities -/

/-- `f n` is negligible compared with `n`. -/
def Small (f : ℕ → ℝ) : Prop := f =o[atTop] (fun n : ℕ => (n : ℝ))

theorem Small.le {f : ℕ → ℝ} (hf : Small f) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, |f n| ≤ c * n := by
  filter_upwards [isLittleO_iff.1 hf hc] with n hn
  simpa using hn

theorem small_of_le {f : ℕ → ℝ} (h : ∀ c > 0, ∀ᶠ n : ℕ in atTop, |f n| ≤ c * n) :
    Small f := by
  refine isLittleO_iff.2 fun c hc => ?_
  filter_upwards [h c hc] with n hn
  simpa using hn

theorem small_of_bounded {f : ℕ → ℝ} (C : ℝ) (h : ∀ n, |f n| ≤ C) : Small f := by
  have h1 : f =O[atTop] (fun _ : ℕ => (1 : ℝ)) :=
    IsBigO.of_bound C (Eventually.of_forall fun n => by simpa using h n)
  refine h1.trans_isLittleO (isLittleO_const_left.2 (Or.inr ?_))
  exact tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop

theorem Small.add {f g : ℕ → ℝ} (hf : Small f) (hg : Small g) : Small fun n => f n + g n :=
  IsLittleO.add hf hg

theorem Small.const_mul {f : ℕ → ℝ} (c : ℝ) (hf : Small f) : Small fun n => c * f n :=
  IsLittleO.const_mul_left hf c

theorem Small.congr {f g : ℕ → ℝ} (hf : Small f) (h : ∀ n, f n = g n) : Small g := by
  rwa [show g = f from funext fun n => (h n).symm]

/-- Betting `Y k` on coin `k` wins nothing in the long run. -/
def Fair (θ : ℝ) (Y : ℕ → ℝ) : Prop :=
  Small fun n => ∑ k ∈ range n, (e lie k - θ) * Y k

/-! ## From runs to digits -/

theorem exists_run (n : ℕ) :
    ∃ M, (text lie M).length ≤ n ∧ n < (text lie (M + 1)).length := by
  induction n with
  | zero =>
    refine ⟨0, by simp [text], ?_⟩
    rw [length_succ]
    rcases runLen_cases lie 0 with h | h <;> omega
  | succ n ih =>
    obtain ⟨M, h1, h2⟩ := ih
    rcases Nat.lt_or_ge (n + 1) (text lie (M + 1)).length with h | h
    · exact ⟨M, by omega, h⟩
    · refine ⟨M + 1, h, ?_⟩
      rw [length_succ lie (M + 1)]
      rcases runLen_cases lie (M + 1) with h' | h' <;> omega

theorem transfer {f : ℕ → ℝ} (hf : ∀ n, |f (n + 1) - f n| ≤ 1)
    (h : Small fun M => f (text lie M).length) : Small f := by
  refine small_of_le fun c hc => ?_
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (h.le (half_pos hc))
  have hbig : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ c / 2 * n :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hc)).eventually_ge_atTop 1
  filter_upwards [hbig, eventually_ge_atTop (text lie M₀).length] with n hn hn₀
  obtain ⟨M, h1, h2⟩ := exists_run lie n
  have hMM : M₀ ≤ M := by
    by_contra hlt
    have := (text_prefix lie (show M + 1 ≤ M₀ by omega)).length_le
    omega
  have hclose : |f n - f (text lie M).length| ≤ 1 := by
    rw [length_succ] at h2
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · rw [← h3]; simp
    · have h4 : n = (text lie M).length + 1 := by
        rcases runLen_cases lie M with h' | h' <;> omega
      rw [h4]; exact hf _
  have hM : |f (text lie M).length| ≤ c / 2 * M := hM₀ M hMM
  have hMn : (M : ℝ) ≤ n := by exact_mod_cast (le_length lie M).trans h1
  have h5 := abs_sub_abs_le_abs_sub (f n) (f (text lie M).length)
  have h6 : c / 2 * (M : ℝ) ≤ c / 2 * n := mul_le_mul_of_nonneg_left hMn (half_pos hc).le
  linarith

/-! ## The arithmetic half of the proof -/

theorem abs_sum_a_le (M : ℕ) : |∑ m ∈ range M, a lie m| ≤ M := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp [abs_a]

/-- The text runs further and further ahead of the point it is read from. -/
theorem length_big {θ : ℝ} (hθ : |θ| < 1) (h0 : Fair lie θ (a lie)) (h : ℕ) :
    ∀ᶠ m in atTop, m + h < (text lie m).length := by
  have key : ∀ M : ℕ, 2 * (((text lie M).length : ℝ) - M)
      = M + ∑ m ∈ range M, e lie m * a lie m := by
    intro M
    induction M with
    | zero => simp [text]
    | succ M ih => rw [length_succ, sum_range_succ, e_mul_a]; push_cast; linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 - |θ|) / 2 := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hc]; linarith
  have hbig : ∀ᶠ M : ℕ in atTop, 2 * (h : ℝ) + 1 ≤ c * M :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hcpos).eventually_ge_atTop _
  filter_upwards [Small.le h0 hcpos, hbig] with M h1 h2
  have h1' : |∑ k ∈ range M, (e lie k - θ) * a lie k| ≤ c * M := h1
  have h3 : ∑ m ∈ range M, e lie m * a lie m
      = θ * ∑ m ∈ range M, a lie m + ∑ m ∈ range M, (e lie m - θ) * a lie m := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun m _ => by ring
  have h4 : |θ * ∑ m ∈ range M, a lie m| ≤ |θ| * M := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_sum_a_le lie M) (abs_nonneg _)
  have h5 := key M
  rw [h3] at h5
  have h6 := (abs_le.1 h1').1
  have h7 := (abs_le.1 h4).1
  have h8 : (M : ℝ) + h < (text lie M).length := by
    have h9 : |θ| * M + 2 * (c * M) = M := by rw [hc]; ring
    linarith
  exact_mod_cast h8

/-- Sums of the hidden sign times the next `h` digits. -/
noncomputable def G (h M : ℕ) : ℝ := ∑ m ∈ range M, t lie m * ∏ i ∈ range h, a lie (m + i)

theorem abs_term (h m : ℕ) : |t lie m * ∏ i ∈ range h, a lie (m + i)| = 1 := by
  rw [abs_mul, abs_t, abs_prod]
  simp [abs_a]

theorem abs_G_le (h M : ℕ) : |G lie h M| ≤ M := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_congr rfl fun m _ => abs_term lie h m]
  simp

theorem G_shift (h M : ℕ) :
    G lie h M = -(∑ m ∈ range M, e lie m * (t lie m * ∏ i ∈ range (h + 1), a lie (m + i)))
      + (t lie 0 * ∏ i ∈ range h, a lie (0 + i)
        - t lie M * ∏ i ∈ range h, a lie (M + i)) := by
  have hstep : ∀ m, t lie (m + 1) * ∏ i ∈ range h, a lie (m + 1 + i)
      = -(e lie m * (t lie m * ∏ i ∈ range (h + 1), a lie (m + i))) := by
    intro m
    rw [t_succ, prod_range_succ']
    have hi : ∀ i, a lie (m + 1 + i) = a lie (m + (i + 1)) := by
      intro i; congr 1; ring
    simp only [hi, Nat.add_zero]
    ring
  have h1 : ∑ m ∈ range M, t lie (m + 1) * ∏ i ∈ range h, a lie (m + 1 + i)
      = -(∑ m ∈ range M, e lie m * (t lie m * ∏ i ∈ range (h + 1), a lie (m + i))) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun m _ => hstep m
  have h2 := sum_range_succ (fun m => t lie m * ∏ i ∈ range h, a lie (m + i)) M
  have h3 := sum_range_succ' (fun m => t lie m * ∏ i ∈ range h, a lie (m + i)) M
  beta_reduce at h2 h3
  unfold G
  linarith

/-- The hidden sign times digits `m, ..., m + h`, using only what is written after
`m` runs. -/
noncomputable def window (h m : ℕ) : ℝ :=
  t lie m * ∏ i ∈ range (h + 1), (2 * ((text lie m).getD (m + i) 1 : ℝ) - 3)

/-- Each extra digit in the window costs a factor `-θ`. -/
theorem G_step {θ : ℝ} (hθ : |θ| < 1) (h0 : Fair lie θ (a lie)) (h : ℕ)
    (hY : Fair lie θ (window lie h)) :
    Small fun M => G lie h M + θ * G lie (h + 1) M := by
  have hdiff : Small fun M => ∑ m ∈ range M, (e lie m - θ)
      * (t lie m * ∏ i ∈ range (h + 1), a lie (m + i) - window lie h m) := by
    refine isLittleO_sum_range_of_tendsto_zero ((tendsto_congr' ?_).2 tendsto_const_nhds)
    filter_upwards [length_big lie hθ h0 h] with m hm
    have hw : window lie h m = t lie m * ∏ i ∈ range (h + 1), a lie (m + i) := by
      unfold window
      congr 1
      refine prod_congr rfl fun i hi => ?_
      have hi' := mem_range.1 hi
      rw [getD_eq_digit lie (by omega)]
      rfl
    rw [hw, sub_self, mul_zero]
  have hy : Small fun M => ∑ m ∈ range M, (e lie m - θ)
      * (t lie m * ∏ i ∈ range (h + 1), a lie (m + i)) := by
    refine (Small.add hY hdiff).congr fun M => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun m _ => by ring
  have hbd : ∀ M, |t lie 0 * ∏ i ∈ range h, a lie (0 + i)
      - t lie M * ∏ i ∈ range h, a lie (M + i)| ≤ 2 := by
    intro M
    have h1 := abs_le.1 (abs_term lie h 0).le
    have h2 := abs_le.1 (abs_term lie h M).le
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  refine ((hy.const_mul (-1)).add (small_of_bounded 2 hbd)).congr fun M => ?_
  have h1 : ∑ m ∈ range M, (e lie m - θ) * (t lie m * ∏ i ∈ range (h + 1), a lie (m + i))
      = ∑ m ∈ range M, e lie m * (t lie m * ∏ i ∈ range (h + 1), a lie (m + i))
        - θ * G lie (h + 1) M := by
    unfold G
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun m _ => by ring
  rw [G_shift lie h M, h1]
  ring

theorem sum_t_small {θ : ℝ} (hθ : |θ| < 1) (h0 : Fair lie θ (a lie))
    (hY : ∀ h, Fair lie θ (window lie h)) : Small fun M => ∑ m ∈ range M, t lie m := by
  have hH : ∀ H : ℕ, Small fun M => G lie 0 M - (-θ) ^ H * G lie H M := by
    intro H
    induction H with
    | zero => exact (small_of_bounded (f := fun _ => 0) 0 (by simp)).congr fun M => by simp
    | succ H ih =>
      refine (ih.add ((G_step lie hθ h0 H (hY H)).const_mul ((-θ) ^ H))).congr fun M => ?_
      rw [pow_succ]
      ring
  refine Small.congr (f := G lie 0) (small_of_le fun c hc => ?_) fun M => by simp [G]
  obtain ⟨H, hH'⟩ := exists_pow_lt_of_lt_one (half_pos hc) hθ
  filter_upwards [(hH H).le (half_pos hc)] with M hM
  have h1 : |(-θ) ^ H * G lie H M| ≤ c / 2 * M := by
    rw [abs_mul, abs_pow, abs_neg]
    exact mul_le_mul hH'.le (abs_G_le lie H M) (abs_nonneg _) (half_pos hc).le
  have h2 := abs_sub_abs_le_abs_sub (G lie 0 M) ((-θ) ^ H * G lie H M)
  linarith

/-- **The arithmetic half.** If three kinds of bets on the coins win nothing in the
long run, the imbalance between 2s and 1s is negligible. -/
theorem imbalance_small {θ : ℝ} (hθ : |θ| < 1) (h0 : Fair lie θ (a lie))
    (h1 : Fair lie θ (fun m => σ m * a lie m)) (h2 : ∀ h, Fair lie θ (window lie h)) :
    Small fun n => ∑ k ∈ range n, a lie k := by
  have hB : Small fun n => ∑ k ∈ range n, σ k * a lie k := by
    refine transfer lie (fun n => ?_) ?_
    · rw [sum_range_succ, add_sub_cancel_left, abs_mul, abs_σ, abs_a, one_mul]
    · have hb : ∀ M, |(t lie M - t lie 0) / 2| ≤ 1 := by
        intro M
        have h3 := abs_le.1 (abs_t lie M).le
        have h4 := abs_le.1 (abs_t lie 0).le
        exact abs_le.2 ⟨by linarith [h3.1, h4.2], by linarith [h3.2, h4.1]⟩
      refine ((sum_t_small lie hθ h0 h2).add (small_of_bounded 1 hb)).congr fun M => ?_
      have := two_mul_sum_σa lie M
      linarith
  refine transfer lie (fun n => ?_) ?_
  · rw [sum_range_succ, add_sub_cancel_left, abs_a]
  · have hb : ∀ M, |3 / 2 * ∑ j ∈ range M, σ j| ≤ 3 / 2 := by
      intro M
      have h3 := abs_le.1 (abs_σ M).le
      have h4 := abs_le.1 (abs_σ 0).le
      rw [sum_σ]
      exact abs_le.2 ⟨by linarith [h3.2, h4.1], by linarith [h3.1, h4.2]⟩
    refine ((small_of_bounded (3 / 2) hb).add
      ((hB.const_mul (θ / 2)).add (Small.const_mul (1 / 2) h1))).congr fun M => ?_
    have h3 : ∑ k ∈ range M, (e lie k - θ) * (σ k * a lie k)
        = ∑ k ∈ range M, e lie k * (σ k * a lie k) - θ * ∑ k ∈ range M, σ k * a lie k := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun m _ => by ring
    have h4 := two_mul_sum_a lie M
    rw [h3]
    linarith

/-- A negligible imbalance means the share of 1s tends to one half. -/
theorem tendsto_share (h : Small fun n => ∑ k ∈ range n, a lie k) :
    Tendsto (fun n : ℕ => (((range n).filter fun k => digit lie k = 1).card : ℝ) / n)
      atTop (𝓝 (1 / 2)) := by
  have hpt : ∀ k, (if digit lie k = 1 then (1 : ℝ) else 0) = (1 - a lie k) / 2 := by
    intro k
    unfold a
    rcases digit_cases lie k with h | h <;> rw [h] <;> norm_num
  have hcard : ∀ n : ℕ, (((range n).filter fun k => digit lie k = 1).card : ℝ)
      = (n - ∑ k ∈ range n, a lie k) / 2 := by
    intro n
    rw [card_filter]
    push_cast
    rw [sum_congr rfl fun k _ => hpt k, ← sum_div, sum_sub_distrib]
    simp
  have h1 : Tendsto (fun n : ℕ => (∑ k ∈ range n, a lie k) / (n : ℝ)) atTop (𝓝 0) :=
    IsLittleO.tendsto_div_nhds_zero h
  have h2 := (h1.const_sub 1).div_const 2
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [hcard]
  field_simp

/-! ## Bets that only look back -/

/-- `g` depends only on the first `n` coins. -/
def LooksBack (n : ℕ) (g : (ℕ → Bool) → ℝ) : Prop :=
  ∀ x y : ℕ → Bool, (∀ i < n, x i = y i) → g x = g y

theorem text_congr {x y : ℕ → Bool} {j : ℕ} (h : ∀ i < j, x i = y i) :
    text x j = text y j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h1 := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have h2 := h j (Nat.lt_succ_self j)
    simp only [text, h1, h2]

theorem looksBack_a (k : ℕ) : LooksBack k fun x => a x k := by
  intro x y h
  simp only [a, ← said_eq_digit, said, text_congr h]

theorem looksBack_window (h k : ℕ) : LooksBack k fun x => window x h k := by
  intro x y hxy
  simp only [window, t, text_congr hxy]

theorem getD_text_cases (lie : ℕ → Bool) (m k : ℕ) :
    (text lie m).getD k 1 = 1 ∨ (text lie m).getD k 1 = 2 := by
  rcases lt_or_ge k (text lie m).length with h | h
  · rw [getD_lt _ h]; exact mem_text lie (List.getElem_mem h)
  · rw [getD_ge _ h]; exact Or.inl rfl

theorem abs_window (lie : ℕ → Bool) (h m : ℕ) : |window lie h m| = 1 := by
  unfold window
  rw [abs_mul, abs_t, abs_prod, one_mul]
  refine prod_eq_one fun i _ => ?_
  rcases getD_text_cases lie m (m + i) with h' | h' <;> rw [h'] <;> norm_num

/-! ## Between squares -/

theorem abs_sub_le_of_step {s : ℕ → ℝ} (hs : ∀ n, |s (n + 1) - s n| ≤ 2) (m d : ℕ) :
    |s (m + d) - s m| ≤ 2 * d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := abs_le.1 (hs (m + d))
    have h2 := abs_le.1 ih
    rw [show m + (d + 1) = m + d + 1 from rfl]
    push_cast
    exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

/-- A slowly changing sequence that is negligible along the squares is negligible. -/
theorem small_of_squares {s : ℕ → ℝ} (hs : ∀ n, |s (n + 1) - s n| ≤ 2)
    (h : Tendsto (fun j : ℕ => (s ((j + 1) ^ 2) / ((j : ℝ) + 1) ^ 2) ^ 2) atTop (𝓝 0)) :
    Small s := by
  refine small_of_le fun c hc => ?_
  have hc2 : 0 < c / 2 := half_pos hc
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (h.eventually_lt_const (pow_pos hc2 2))
  obtain ⟨K, hK⟩ := exists_nat_ge (8 / c)
  filter_upwards [eventually_ge_atTop ((J + K + 1) ^ 2)] with n hn
  obtain ⟨q, hq⟩ : ∃ q, q = Nat.sqrt n := ⟨_, rfl⟩
  have hq1 : J + K + 1 ≤ q := by rw [hq]; exact Nat.le_sqrt'.2 hn
  have hq2 : q ^ 2 ≤ n := by rw [hq]; exact Nat.sqrt_le' n
  have hq3 : n < (q + 1) ^ 2 := by rw [hq]; exact Nat.lt_succ_sqrt' n
  obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, n = (j + 1) ^ 2 + d := ⟨n - (j + 1) ^ 2, by omega⟩
  have hd : d ≤ 2 * (j + 1) := by nlinarith
  have hpos : (0 : ℝ) < ((j : ℝ) + 1) ^ 2 := by positivity
  have h1 : |s ((j + 1) ^ 2)| ≤ c / 2 * ((j : ℝ) + 1) ^ 2 := by
    have h2 := abs_lt_of_sq_lt_sq (hJ j (by omega)) hc2.le
    rw [abs_div, abs_of_pos hpos, div_lt_iff₀ hpos] at h2
    exact h2.le
  have h3 := abs_sub_le_of_step hs ((j + 1) ^ 2) d
  have h4 := abs_sub_abs_le_abs_sub (s ((j + 1) ^ 2 + d)) (s ((j + 1) ^ 2))
  have hd' : (d : ℝ) ≤ 2 * ((j : ℝ) + 1) := by exact_mod_cast hd
  have h5 : 8 / c ≤ (j : ℝ) + 1 := by
    refine hK.trans ?_
    have : K ≤ j + 1 := by omega
    exact_mod_cast this
  have h6 : 8 ≤ ((j : ℝ) + 1) * c := (div_le_iff₀ hc).1 h5
  have h7 : 4 * ((j : ℝ) + 1) ≤ c / 2 * ((j : ℝ) + 1) ^ 2 := by nlinarith
  have h8 : (0 : ℝ) ≤ c * d := by positivity
  push_cast
  nlinarith

/-! ## No betting system beats the coins -/

section Coins

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L : ℕ → Ω → Bool}

theorem exists_finite_form {n : ℕ} {g : (ℕ → Bool) → ℝ} (hg : LooksBack n g) :
    ∃ φ : ((i : range n) → Bool) → ℝ, ∀ x : ℕ → Bool, g x = φ fun i => x i := by
  refine ⟨fun v => g fun k => if h : k ∈ range n then v ⟨k, h⟩ else false, fun x => ?_⟩
  refine hg _ _ fun i hi => ?_
  rw [dite_eq_left (mem_range.2 hi)]

theorem LooksBack.measurable {n : ℕ} {g : (ℕ → Bool) → ℝ} (hg : LooksBack n g)
    (hL : ∀ k, Measurable (L k)) : Measurable fun ω => g fun k => L k ω := by
  obtain ⟨φ, hφ⟩ := exists_finite_form hg
  have h : (fun ω => g fun k => L k ω) = φ ∘ fun ω (i : range n) => L i ω :=
    funext fun ω => hφ _
  rw [h]
  exact (measurable_of_finite φ).comp (measurable_pi_iff.2 fun i => hL i)

theorem LooksBack.integrable [IsProbabilityMeasure μ] {n : ℕ} {g : (ℕ → Bool) → ℝ}
    (hg : LooksBack n g) (hL : ∀ k, Measurable (L k)) (C : ℝ) (hC : ∀ x, |g x| ≤ C) :
    Integrable (fun ω => g fun k => L k ω) μ :=
  Integrable.of_bound (hg.measurable hL).aestronglyMeasurable C
    (Eventually.of_forall fun ω => by simpa using hC _)

theorem looksBack_coin (θ : ℝ) (n : ℕ) : LooksBack (n + 1) fun x => e x n - θ := by
  intro x y h
  simp only [e, h n (Nat.lt_succ_self n)]

theorem integral_coin [IsProbabilityMeasure μ] {p : ℝ} (hL : ∀ k, Measurable (L k))
    (hlie : ∀ k, μ.real {ω | L k ω = true} = p) (n : ℕ) :
    ∫ ω, (e (fun k => L k ω) n - (1 - 2 * p)) ∂μ = 0 := by
  have hm : MeasurableSet {ω | L n ω = true} := hL n (measurableSet_singleton true)
  have h1 : (fun ω => e (fun k => L k ω) n - (1 - 2 * p))
      = fun ω => 2 * p - 2 * Set.indicator {ω | L n ω = true} (1 : Ω → ℝ) ω := by
    funext ω
    by_cases h : L n ω = true
    · rw [Set.indicator_of_mem (show ω ∈ {ω | L n ω = true} from h)]
      simp only [e, h, ite_true, Pi.one_apply]; ring
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | L n ω = true} from h)]
      simp only [e, h, ite_false, Bool.false_eq_true]; ring
  have h2 : Integrable (fun ω => 2 * Set.indicator {ω | L n ω = true} (1 : Ω → ℝ) ω) μ :=
    ((integrable_const (1 : ℝ)).indicator hm).const_mul 2
  rw [h1, integral_sub (integrable_const _) h2, integral_const, integral_const_mul,
    integral_indicator_one hm, hlie n]
  simp

/-- A bet that only looks back has expected winnings zero. -/
theorem integral_coin_mul [IsProbabilityMeasure μ] {p : ℝ} (hL : ∀ k, Measurable (L k))
    (hind : iIndepFun L μ) (hlie : ∀ k, μ.real {ω | L k ω = true} = p) {n : ℕ}
    {g : (ℕ → Bool) → ℝ} (hg : LooksBack n g) :
    ∫ ω, (e (fun k => L k ω) n - (1 - 2 * p)) * g (fun k => L k ω) ∂μ = 0 := by
  obtain ⟨φ, hφ⟩ := exists_finite_form hg
  have hdisj : Disjoint ({n} : Finset ℕ) (range n) := by simp
  have hZ : (fun ω => g fun k => L k ω) = φ ∘ fun ω (i : range n) => L i ω :=
    funext fun ω => hφ _
  have hX : (fun ω => e (fun k => L k ω) n - (1 - 2 * p))
      = (fun v : (({n} : Finset ℕ) → Bool) =>
          (if v ⟨n, mem_singleton_self n⟩ then (-1 : ℝ) else 1) - (1 - 2 * p))
        ∘ fun ω (i : ({n} : Finset ℕ)) => L i ω := rfl
  have hI : IndepFun (fun ω => e (fun k => L k ω) n - (1 - 2 * p))
      (fun ω => g fun k => L k ω) μ := by
    rw [hX, hZ]
    exact (iIndepFun.indepFun_finset {n} (range n) hdisj hind hL).comp
      (measurable_of_finite _) (measurable_of_finite _)
  rw [hI.integral_fun_mul_eq_mul_integral
      ((looksBack_coin _ n).measurable hL).aestronglyMeasurable
      (hg.measurable hL).aestronglyMeasurable,
    integral_coin hL hlie n, zero_mul]

/-- Total winnings after `n` coins. -/
noncomputable def winnings (θ : ℝ) (Y : ℕ → (ℕ → Bool) → ℝ) (n : ℕ) (x : ℕ → Bool) : ℝ :=
  ∑ k ∈ range n, (e x k - θ) * Y k x

theorem abs_bet_le {θ : ℝ} (hθ : |θ| ≤ 1) {Y : ℕ → (ℕ → Bool) → ℝ} (hb : ∀ k x, |Y k x| ≤ 1)
    (k : ℕ) (x : ℕ → Bool) : |(e x k - θ) * Y k x| ≤ 2 := by
  have h1 := abs_le.1 hθ
  have h2 : |e x k - θ| ≤ 2 := by
    unfold e
    split
    · exact abs_le.2 ⟨by linarith [h1.2], by linarith [h1.1]⟩
    · exact abs_le.2 ⟨by linarith [h1.2], by linarith [h1.1]⟩
  rw [abs_mul]
  calc |e x k - θ| * |Y k x| ≤ 2 * 1 := mul_le_mul h2 (hb k x) (abs_nonneg _) (by norm_num)
    _ = 2 := by norm_num

theorem abs_winnings_le {θ : ℝ} (hθ : |θ| ≤ 1) {Y : ℕ → (ℕ → Bool) → ℝ}
    (hb : ∀ k x, |Y k x| ≤ 1) (n : ℕ) (x : ℕ → Bool) : |winnings θ Y n x| ≤ 2 * n := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun k _ => abs_bet_le hθ hb k x).trans ?_
  simp [mul_comm]

theorem looksBack_winnings (θ : ℝ) {Y : ℕ → (ℕ → Bool) → ℝ} (hY : ∀ k, LooksBack k (Y k))
    (n : ℕ) : LooksBack n (winnings θ Y n) := by
  intro x y h
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.1 hk
  rw [hY k x y fun i hi => h i (hi.trans hk')]
  simp only [e, h k hk']

/-- The typical size of the winnings after `n` coins is at most `2 √n`. -/
theorem second_moment [IsProbabilityMeasure μ] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hL : ∀ k, Measurable (L k)) (hind : iIndepFun L μ)
    (hlie : ∀ k, μ.real {ω | L k ω = true} = p) {Y : ℕ → (ℕ → Bool) → ℝ}
    (hY : ∀ k, LooksBack k (Y k)) (hb : ∀ k x, |Y k x| ≤ 1) (n : ℕ) :
    ∫ ω, (winnings (1 - 2 * p) Y n fun k => L k ω) ^ 2 ∂μ ≤ 4 * n := by
  have hθ : |1 - 2 * p| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  induction n with
  | zero => simp [winnings]
  | succ n ih =>
    have hW := looksBack_winnings (1 - 2 * p) hY n
    have hYW : LooksBack n fun x => Y n x * winnings (1 - 2 * p) Y n x := fun x y h => by
      simp only [hY n x y h, hW x y h]
    have hbet : LooksBack (n + 1) fun x => ((e x n - (1 - 2 * p)) * Y n x) ^ 2 := fun x y h => by
      simp only [looksBack_coin (1 - 2 * p) n x y h,
        hY n x y fun i hi => h i (hi.trans n.lt_succ_self)]
    have hcross : LooksBack (n + 1) fun x =>
        (e x n - (1 - 2 * p)) * (Y n x * winnings (1 - 2 * p) Y n x) := fun x y h => by
      simp only [looksBack_coin (1 - 2 * p) n x y h,
        hYW x y fun i hi => h i (hi.trans n.lt_succ_self)]
    have i1 : Integrable (fun ω => (winnings (1 - 2 * p) Y n fun k => L k ω) ^ 2) μ := by
      refine LooksBack.integrable (n := n) (g := fun x => winnings (1 - 2 * p) Y n x ^ 2)
        (fun x y h => by simp only [hW x y h]) hL ((2 * n) ^ 2) fun x => ?_
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_winnings_le hθ hb n x) 2
    have i2 : Integrable (fun ω => 2 * ((e (fun k => L k ω) n - (1 - 2 * p))
        * (Y n (fun k => L k ω) * winnings (1 - 2 * p) Y n fun k => L k ω))) μ := by
      refine (hcross.integrable hL (2 * (2 * n)) fun x => ?_).const_mul 2
      rw [← mul_assoc, abs_mul]
      exact mul_le_mul (abs_bet_le hθ hb n x) (abs_winnings_le hθ hb n x) (abs_nonneg _)
        (by norm_num)
    have i3 : Integrable (fun ω => ((e (fun k => L k ω) n - (1 - 2 * p))
        * Y n fun k => L k ω) ^ 2) μ := by
      refine hbet.integrable hL (2 ^ 2) fun x => ?_
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_bet_le hθ hb n x) 2
    have hexp : (fun ω => (winnings (1 - 2 * p) Y (n + 1) fun k => L k ω) ^ 2)
        = fun ω => (winnings (1 - 2 * p) Y n fun k => L k ω) ^ 2
          + 2 * ((e (fun k => L k ω) n - (1 - 2 * p))
            * (Y n (fun k => L k ω) * winnings (1 - 2 * p) Y n fun k => L k ω))
          + ((e (fun k => L k ω) n - (1 - 2 * p)) * Y n fun k => L k ω) ^ 2 := by
      funext ω
      have : winnings (1 - 2 * p) Y (n + 1) (fun k => L k ω)
          = winnings (1 - 2 * p) Y n (fun k => L k ω)
            + (e (fun k => L k ω) n - (1 - 2 * p)) * Y n fun k => L k ω := sum_range_succ _ _
      rw [this]; ring
    have h4 : ∫ ω, ((e (fun k => L k ω) n - (1 - 2 * p)) * Y n fun k => L k ω) ^ 2 ∂μ ≤ 4 := by
      calc _ ≤ ∫ _, (4 : ℝ) ∂μ := by
            refine integral_mono i3 (integrable_const _) fun ω => ?_
            have := pow_le_pow_left₀ (abs_nonneg _) (abs_bet_le hθ hb n fun k => L k ω) 2
            rw [sq_abs] at this
            norm_num at this
            exact this
        _ = 4 := by simp
    have h5 := integral_add (i1.add i2) i3
    simp only [Pi.add_apply] at h5
    rw [hexp, h5, integral_add i1 i2, integral_const_mul,
      integral_coin_mul hL hind hlie hYW]
    push_cast
    linarith

theorem ae_tendsto_zero {f : ℕ → Ω → ℝ} (hm : ∀ j, Measurable (f j))
    (hf : ∀ j, Integrable (f j) μ) (h0 : ∀ j ω, 0 ≤ f j ω)
    (hs : Summable fun j => ∫ ω, f j ω ∂μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun j => f j ω) atTop (𝓝 0) := by
  have h1 : ∫⁻ ω, ∑' j, ENNReal.ofReal (f j ω) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum fun j => (hm j).ennreal_ofReal.aemeasurable]
    have h2 : ∀ j, ∫⁻ ω, ENNReal.ofReal (f j ω) ∂μ = ENNReal.ofReal (∫ ω, f j ω ∂μ) := fun j =>
      (ofReal_integral_eq_lintegral_ofReal (hf j) (Eventually.of_forall (h0 j))).symm
    simp_rw [h2]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => integral_nonneg (h0 j)) hs]
    exact ENNReal.ofReal_ne_top
  have hmeas : Measurable fun ω => ∑' j, ENNReal.ofReal (f j ω) :=
    Measurable.tsum fun j => (hm j).ennreal_ofReal
  filter_upwards [ae_lt_top hmeas h1] with ω hω
  have h2 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  simpa [Function.comp_def, ENNReal.toReal_ofReal (h0 _ ω)] using h3

/-- **The probability half.** With probability 1, a bounded betting system that only
looks back wins nothing in the long run. -/
theorem fair_game [IsProbabilityMeasure μ] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hL : ∀ k, Measurable (L k)) (hind : iIndepFun L μ)
    (hlie : ∀ k, μ.real {ω | L k ω = true} = p) {Y : ℕ → (ℕ → Bool) → ℝ}
    (hY : ∀ k, LooksBack k (Y k)) (hb : ∀ k x, |Y k x| ≤ 1) :
    ∀ᵐ ω ∂μ, Fair (fun k => L k ω) (1 - 2 * p) fun k => Y k fun i => L i ω := by
  have hθ : |1 - 2 * p| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hloc : ∀ j : ℕ, LooksBack ((j + 1) ^ 2) fun x =>
      (winnings (1 - 2 * p) Y ((j + 1) ^ 2) x / ((j : ℝ) + 1) ^ 2) ^ 2 := fun j x y h => by
    simp only [looksBack_winnings (1 - 2 * p) hY _ x y h]
  have hint : ∀ j : ℕ, Integrable (fun ω =>
      (winnings (1 - 2 * p) Y ((j + 1) ^ 2) (fun k => L k ω) / ((j : ℝ) + 1) ^ 2) ^ 2) μ := by
    intro j
    refine (hloc j).integrable hL (2 ^ 2) fun x => ?_
    have hpos : (0 : ℝ) < ((j : ℝ) + 1) ^ 2 := by positivity
    rw [abs_pow, abs_div, abs_of_pos hpos]
    refine pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hpos).2 ?_) 2
    have := abs_winnings_le hθ hb ((j + 1) ^ 2) x
    push_cast at this
    exact this
  have hle : ∀ j : ℕ, ∫ ω, (winnings (1 - 2 * p) Y ((j + 1) ^ 2) (fun k => L k ω)
      / ((j : ℝ) + 1) ^ 2) ^ 2 ∂μ ≤ 4 * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) := by
    intro j
    have hpos : (0 : ℝ) < ((j : ℝ) + 1) ^ 2 := by positivity
    have h1 := second_moment hp0 hp1 hL hind hlie hY hb ((j + 1) ^ 2)
    simp_rw [div_pow]
    rw [integral_div]
    push_cast at h1 ⊢
    rw [div_le_iff₀ (by positivity)]
    refine h1.trans (le_of_eq ?_)
    field_simp
  have hsum : Summable fun j : ℕ => ∫ ω, (winnings (1 - 2 * p) Y ((j + 1) ^ 2) (fun k => L k ω)
      / ((j : ℝ) + 1) ^ 2) ^ 2 ∂μ := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun ω => sq_nonneg _) hle ?_
    exact ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left 4
  filter_upwards [ae_tendsto_zero (fun j => (hloc j).measurable hL) hint
    (fun j ω => sq_nonneg _) hsum] with ω hω
  refine small_of_squares (s := fun n => winnings (1 - 2 * p) Y n fun k => L k ω) (fun n => ?_) hω
  have : winnings (1 - 2 * p) Y (n + 1) (fun k => L k ω)
      = winnings (1 - 2 * p) Y n (fun k => L k ω)
        + (e (fun k => L k ω) n - (1 - 2 * p)) * Y n fun k => L k ω := sum_range_succ _ _
  rw [this, add_sub_cancel_left]
  exact abs_bet_le hθ hb n _

/-- **The random liar is balanced.** If every run gets the wrong length with the same
chance `p`, independently, and `p` is strictly between 0 and 1, then with probability 1
exactly half of the digits are 1s in the long run. -/
theorem balanced [IsProbabilityMeasure μ] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hL : ∀ k, Measurable (L k)) (hind : iIndepFun L μ)
    (hlie : ∀ k, μ.real {ω | L k ω = true} = p) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      (((range n).filter fun k => digit (fun i => L i ω) k = 1).card : ℝ) / n)
      atTop (𝓝 (1 / 2)) := by
  have hθ : |1 - 2 * p| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  have h0 := fair_game (Y := fun k x => a x k) hp0.le hp1.le hL hind hlie looksBack_a
    fun k x => (abs_a x k).le
  have h1 := fair_game (Y := fun k x => σ k * a x k) hp0.le hp1.le hL hind hlie
    (fun k x y h => by simp only [looksBack_a k x y h])
    fun k x => by rw [abs_mul, abs_σ, abs_a, one_mul]
  have h2 : ∀ᵐ ω ∂μ, ∀ h, Fair (fun k => L k ω) (1 - 2 * p) (window (fun k => L k ω) h) :=
    ae_all_iff.2 fun h => fair_game (Y := fun k x => window x h k) hp0.le hp1.le hL hind hlie
      (looksBack_window h) fun k x => (abs_window x h k).le
  filter_upwards [h0, h1, h2] with ω w0 w1 w2
  exact tendsto_share _ (imbalance_small _ hθ w0 w1 w2)

end Coins

/-! ## A concrete liar: flip a biased coin before every run -/

/-- One biased coin: `true` (a lie) with chance `p`. -/
noncomputable def coin (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

theorem isProbabilityMeasure_coin {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (coin p) := by
  constructor
  have h : ENNReal.ofReal p + ENNReal.ofReal (1 - p) = 1 := by
    rw [← ENNReal.ofReal_add hp0 (by linarith)]
    simp
  simpa [coin] using h

/-- An endless row of independent flips of the coin. -/
noncomputable def flips (p : ℝ) : Measure (ℕ → Bool) := Measure.infinitePi fun _ => coin p

theorem isProbabilityMeasure_flips {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (flips p) := by
  have := isProbabilityMeasure_coin hp0 hp1
  unfold flips
  infer_instance

theorem iIndepFun_flips {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    iIndepFun (fun (k : ℕ) (lie : ℕ → Bool) => lie k) (flips p) := by
  have := isProbabilityMeasure_coin hp0 hp1
  exact iIndepFun_infinitePi (P := fun _ : ℕ => coin p) (X := fun _ (b : Bool) => b)
    fun _ => measurable_id

theorem flips_lie {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    (flips p).real {lie | lie k = true} = p := by
  have := isProbabilityMeasure_coin hp0 hp1
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ => coin p) k).measure_preimage
    (measurableSet_singleton true).nullMeasurableSet
  have hs : {lie : ℕ → Bool | lie k = true}
      = Function.eval (β := fun _ : ℕ => Bool) k ⁻¹' {true} := rfl
  rw [measureReal_def, hs, flips, h]
  simp [coin, hp0]

/-- `balanced` for an endless row of independent flips of a biased coin. This also
shows that the assumptions of `balanced` can be met. -/
theorem balanced_coins {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ᵐ lie ∂(flips p),
      Tendsto (fun n : ℕ => (((range n).filter fun k => digit lie k = 1).card : ℝ) / n)
        atTop (𝓝 (1 / 2)) := by
  have := isProbabilityMeasure_flips hp0.le hp1.le
  have key := balanced hp0 hp1 (fun k => measurable_pi_apply k)
    (iIndepFun_flips hp0.le hp1.le) (flips_lie hp0.le hp1.le)
  exact key

/-! ## Sanity checks: the definitions produce the right texts -/

/-- Never lying gives the Kolakoski sequence. -/
example : text (fun _ => false) 14
    = [1, 2, 2, 1, 1, 2, 1, 2, 2, 1, 2, 2, 1, 1, 2, 1, 1, 2, 2, 1, 2] := by decide

/-- Always lying gives its mirror image (without the first digit). -/
example : text (fun _ => true) 7 = [1, 1, 2, 2, 1, 2, 1, 1, 2, 1, 1] := by decide

end RandomLiar

#print axioms RandomLiar.balanced
#print axioms RandomLiar.balanced_coins
