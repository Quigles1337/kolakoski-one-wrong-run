/-
One lie in a self-describing text
=================================

The texts here use two digits, `m` and `n`, and list their own run lengths.
With `m = 1` and `n = 2` this is the Kolakoski sequence 1 2 2 1 1 2 1 2 2 1 ...

Somewhere, one run is given the wrong length. After that the text goes back to
describing itself honestly. What happens to everything after the lie?

* `perfect_liar`   Lying about every run gives the honest text with its two
                   digits swapped.
* `heals`          If `m` and `n` have the same parity, the lie never spreads.
                   Each generation is the honest text, word for word, plus one
                   patch. `one_lie_heals` says this for an actual lie.
* `negative`       If they have different parity, two generations after the lie
                   the text is the honest one with its digits swapped.
* `ghost`          If the lie was in a run of the even digit, then two further
                   generations on, the text is only ever out of step with the
                   honest one by a constant plus a multiple of `m + n`.

Core Lean only: no Mathlib and no unproven steps. Ported from `one_lie.v`.
-/

namespace OneLie

/-! ### Writing a text from its run lengths -/

/-- The digits alternate from run to run. A phase says whose turn it is:
`true` writes `m`, `false` writes `n`. -/
def digit (m n : Nat) : Bool → Nat
  | true => m
  | false => n

/-- Swap the two digits. -/
def swap (m n x : Nat) : Nat := m + n - x

/-- Read a list of run lengths and write out the runs. -/
def write (m n : Nat) : Bool → List Nat → List Nat
  | _, [] => []
  | c, r :: w => List.replicate r (digit m n c) ++ write m n (!c) w

/-- The phase once `k` runs have been written. -/
def after (c : Bool) (k : Nat) : Bool := if k % 2 = 0 then c else !c

/-- Every entry is one of the two digits. -/
def IsText (m n : Nat) (w : List Nat) : Prop := ∀ x ∈ w, x = m ∨ x = n

/-- The sum of a list of run lengths: how much text it describes. -/
def total : List Nat → Nat
  | [] => 0
  | r :: w => r + total w

theorem after_succ (c : Bool) (k : Nat) : after (!c) k = after c (k + 1) := by
  unfold after
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have h' : (k + 1) % 2 = 1 := by omega
    simp [h, h']
  · have h' : (k + 1) % 2 = 0 := by omega
    simp [h, h']

theorem after_add (c : Bool) (a b : Nat) : after (after c a) b = after c (a + b) := by
  unfold after
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · have h : (a + b) % 2 = 0 := by omega
    simp [ha, hb, h]
  · have h : (a + b) % 2 = 1 := by omega
    simp [ha, hb, h]
  · have h : (a + b) % 2 = 1 := by omega
    simp [ha, hb, h]
  · have h : (a + b) % 2 = 0 := by omega
    simp [ha, hb, h]

theorem after_congr (c : Bool) {a b : Nat} (h : a % 2 = b % 2) :
    after c a = after c b := by
  unfold after
  rw [h]

theorem after_odd_gap (c : Bool) (a : Nat) {b : Nat} (h : b % 2 = 1) :
    after c (a + b) = !(after c a) := by
  unfold after
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha
  · have h' : (a + b) % 2 = 1 := by omega
    simp [ha, h']
  · have h' : (a + b) % 2 = 0 := by omega
    simp [ha, h']

/-- The key fact: what a tail writes depends on what came before it only
through the parity of how many runs came before. -/
theorem write_append (m n : Nat) (u v : List Nat) (c : Bool) :
    write m n c (u ++ v) = write m n c u ++ write m n (after c u.length) v := by
  induction u generalizing c with
  | nil => simp [write, after]
  | cons r u ih =>
    simp only [List.cons_append, write, List.length_cons]
    rw [ih, after_succ, List.append_assoc]

theorem length_write (m n : Nat) (w : List Nat) (c : Bool) :
    (write m n c w).length = total w := by
  induction w generalizing c with
  | nil => simp [write, total]
  | cons r w ih => simp [write, total, ih]

theorem isText_write (m n : Nat) (w : List Nat) (c : Bool) :
    IsText m n (write m n c w) := by
  induction w generalizing c with
  | nil => intro x hx; simp [write] at hx
  | cons r w ih =>
    intro x hx
    simp only [write, List.mem_append] at hx
    rcases hx with hx | hx
    · have e := List.eq_of_mem_replicate hx
      cases c <;> simp [e, digit]
    · exact ih _ x hx

theorem swap_digit (m n : Nat) (c : Bool) :
    swap m n (digit m n c) = digit m n (!c) := by
  cases c <;> simp [swap, digit]

/-- Start in the other phase and you write the same text with digits swapped. -/
theorem write_not (m n : Nat) (w : List Nat) (c : Bool) :
    write m n (!c) w = (write m n c w).map (swap m n) := by
  induction w generalizing c with
  | nil => simp [write]
  | cons r w ih =>
    simp only [write, List.map_append, List.map_replicate, swap_digit]
    rw [ih (!c)]

/-! ### The perfect liar -/

/-- The first `k` digits of an infinite text. -/
def pre (s : Nat → Nat) (k : Nat) : List Nat := (List.range k).map s

/-- The runs of `s` are as long as `s` says they are. -/
def Honest (m n : Nat) (c : Bool) (s : Nat → Nat) : Prop :=
  ∀ k, write m n c (pre s k) = pre s (total (pre s k))

/-- Every run of `s` has the length `s` says it does *not* have. -/
def AlwaysLies (m n : Nat) (c : Bool) (s : Nat → Nat) : Prop :=
  ∀ k, write m n c ((pre s k).map (swap m n))
    = pre s (total ((pre s k).map (swap m n)))

theorem perfect_liar {m n : Nat} {c : Bool} {s : Nat → Nat}
    (hs : ∀ i, s i = m ∨ s i = n) (h : Honest m n c s) :
    AlwaysLies m n (!c) (fun i => swap m n (s i)) := by
  intro k
  have e : (pre (fun i => swap m n (s i)) k).map (swap m n) = pre s k := by
    simp only [pre, List.map_map]
    apply List.map_congr_left
    intro i _
    have := hs i
    simp only [Function.comp_apply, swap]
    omega
  rw [e, write_not, h k]
  simp [pre, List.map_map, Function.comp_def]

/-! ### Generations -/

/-- A state is (what has been read, what is written but not yet read). -/
abbrev State := List Nat × List Nat

/-- One generation reads all the unread text and writes what it describes. -/
def gen (m n : Nat) (c₀ : Bool) (s : State) : State :=
  (s.1 ++ s.2, write m n (after c₀ s.1.length) s.2)

def run (m n : Nat) (c₀ : Bool) : Nat → State → State
  | 0, s => s
  | k + 1, s => gen m n c₀ (run m n c₀ k s)

/-- Everything read by generation `k`. -/
def old (m n : Nat) (c₀ : Bool) (k : Nat) (s : State) : List Nat := (run m n c₀ k s).1

/-- What generation `k` wrote. -/
def new (m n : Nat) (c₀ : Bool) (k : Nat) (s : State) : List Nat := (run m n c₀ k s).2

theorem old_succ (m n : Nat) (c₀ : Bool) (k : Nat) (s : State) :
    old m n c₀ (k + 1) s = old m n c₀ k s ++ new m n c₀ k s := rfl

theorem new_succ (m n : Nat) (c₀ : Bool) (k : Nat) (s : State) :
    new m n c₀ (k + 1) s
      = write m n (after c₀ (old m n c₀ k s).length) (new m n c₀ k s) := rfl

/-- Where a lie enters. The text has read `p ++ [m]` and is honest so far, with
`T` still unread. Saying `n` instead of `m` adds `n - m` copies of that run's
digit. (The opposite lie, `m` instead of `n`, is the same picture with the roles
of the honest and the lied text exchanged.) -/
theorem the_lie {m n : Nat} (hmn : m ≤ n) (c₀ : Bool) (p T : List Nat)
    (h : write m n c₀ (p ++ [m]) = (p ++ [m]) ++ T) :
    write m n c₀ (p ++ [n])
      = (p ++ [m]) ++ (T ++ List.replicate (n - m) (digit m n (after c₀ p.length))) := by
  have e : write m n c₀ (p ++ [n]) = write m n c₀ (p ++ [m])
      ++ List.replicate (n - m) (digit m n (after c₀ p.length)) := by
    rw [write_append, write_append]
    simp only [write, List.append_nil, List.append_assoc, List.replicate_append_replicate]
    have hm : m + (n - m) = n := by omega
    rw [hm]
  rw [e, h, List.append_assoc]

/-! ### Same parity: the lie never spreads -/

/-- The first patch is whatever the lie added. Each later patch is what the
previous patch describes. -/
def patch (m n : Nat) (c₀ : Bool) (P T I : List Nat) : Nat → List Nat
  | 0 => I
  | k + 1 => write m n (after c₀ (old m n c₀ (k + 1) (P, T)).length) (patch m n c₀ P T I k)

theorem isText_patch {m n : Nat} (c₀ : Bool) (P T : List Nat) {I : List Nat}
    (hI : IsText m n I) (k : Nat) : IsText m n (patch m n c₀ P T I k) := by
  cases k with
  | zero => exact hI
  | succ k => exact isText_write _ _ _ _

theorem total_mod_two {m n : Nat} (hmn : m % 2 = n % 2) {w : List Nat}
    (hw : IsText m n w) : total w % 2 = (m * w.length) % 2 := by
  induction w with
  | nil => simp [total]
  | cons x w ih =>
    have hx : x % 2 = m % 2 := by
      rcases hw x (by simp) with h | h <;> omega
    have hi := ih (fun y hy => hw y (by simp [hy]))
    simp only [total, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

theorem even_total {m n : Nat} (hmn : m % 2 = n % 2) {w : List Nat}
    (hw : IsText m n w) (hlen : w.length % 2 = 0) : total w % 2 = 0 := by
  rw [total_mod_two hmn hw, Nat.mul_mod, hlen, Nat.mul_zero, Nat.zero_mod]

theorem heals {m n : Nat} (hmn : m % 2 = n % 2) (c₀ : Bool) (P T : List Nat)
    {I : List Nat} (hI : IsText m n I) (hlen : I.length % 2 = 0) (k : Nat) :
    new m n c₀ k (P, T ++ I) = new m n c₀ k (P, T) ++ patch m n c₀ P T I k
    ∧ (patch m n c₀ P T I k).length % 2 = 0
    ∧ (old m n c₀ k (P, T ++ I)).length % 2 = (old m n c₀ k (P, T)).length % 2 := by
  induction k with
  | zero => exact ⟨rfl, hlen, rfl⟩
  | succ k ih =>
    obtain ⟨hn, hp, hd⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · have h1 := after_congr c₀ hd
      have h2 : after c₀ ((old m n c₀ k (P, T ++ I)).length + (new m n c₀ k (P, T)).length)
          = after c₀ (old m n c₀ (k + 1) (P, T)).length := by
        apply after_congr
        rw [old_succ, List.length_append]
        omega
      rw [new_succ, new_succ, hn, write_append, after_add, h1, h2, patch]
    · rw [patch, length_write]
      exact even_total hmn (isText_patch c₀ P T hI k) hp
    · simp only [old_succ, hn, List.length_append]
      omega

/-- `heals`, for an actual lie: run number `p.length + 1` should have length `m`
and is given length `n`. -/
theorem one_lie_heals {m n : Nat} (hmn : m ≤ n) (hpar : m % 2 = n % 2) (c₀ : Bool)
    (p T : List Nat) (k : Nat) :
    new m n c₀ k (p ++ [m], T ++ List.replicate (n - m) (digit m n (after c₀ p.length)))
      = new m n c₀ k (p ++ [m], T)
        ++ patch m n c₀ (p ++ [m]) T
            (List.replicate (n - m) (digit m n (after c₀ p.length))) k := by
  refine (heals hpar c₀ (p ++ [m]) T ?_ ?_ k).1
  · intro x hx
    have e := List.eq_of_mem_replicate hx
    cases hc : after c₀ p.length <;> simp [e, hc, digit]
  · rw [List.length_replicate]
    omega

/-! ### Different parity: the lie takes over, on a schedule -/

/-- Generation 1: still the honest text (it has only been pushed along). -/
theorem echo (m n : Nat) (c₀ : Bool) (P T I : List Nat) :
    ∃ J, new m n c₀ 1 (P, T ++ I) = new m n c₀ 1 (P, T) ++ J ∧ J.length = total I :=
  ⟨write m n (after (after c₀ P.length) T.length) I,
    write_append m n T I (after c₀ P.length), length_write _ _ _ _⟩

/-- Generation 2: the honest text with its digits swapped. -/
theorem negative (m n : Nat) (c₀ : Bool) (P T : List Nat) {I : List Nat}
    (hI : I.length % 2 = 1) :
    ∃ J, new m n c₀ 2 (P, T ++ I) = (new m n c₀ 2 (P, T)).map (swap m n) ++ J := by
  obtain ⟨J₁, h₁, _⟩ := echo m n c₀ P T I
  have eL : new m n c₀ 2 (P, T ++ I)
      = write m n (after c₀ (P ++ (T ++ I)).length) (new m n c₀ 1 (P, T ++ I)) := rfl
  have eH : new m n c₀ 2 (P, T)
      = write m n (after c₀ (P ++ T).length) (new m n c₀ 1 (P, T)) := rfl
  have hc : after c₀ (P ++ (T ++ I)).length = !(after c₀ (P ++ T).length) := by
    have hl : (P ++ (T ++ I)).length = (P ++ T).length + I.length := by
      simp [Nat.add_assoc]
    rw [hl]
    exact after_odd_gap c₀ _ hI
  refine ⟨write m n (after (after c₀ (P ++ (T ++ I)).length)
    (new m n c₀ 1 (P, T)).length) J₁, ?_⟩
  rw [eL, h₁, write_append, eH, hc, write_not]

theorem total_append (u v : List Nat) : total (u ++ v) = total u + total v := by
  induction u with
  | nil => simp [total]
  | cons x u ih =>
    simp only [List.cons_append, total, ih]
    omega

theorem total_replicate (k x : Nat) : total (List.replicate k x) = k * x := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    simp only [List.replicate_succ, total, ih, Nat.add_mul, Nat.one_mul]
    omega

/-- Swap every digit and every length, and the amount of text two generations
down changes only by a multiple of `m + n`. The reason is
`(s - a)(s - b) = ab + s(s - a - b)`, with `s = m + n`. -/
theorem slip {m n : Nat} {u : List Nat} (hu : IsText m n u) (c : Bool) :
    ∃ x y, total (write m n (!c) (u.map (swap m n))) + x * (m + n)
      = total (write m n c u) + y * (m + n) := by
  induction u generalizing c with
  | nil => exact ⟨0, 0, by simp [write, total]⟩
  | cons r u ih =>
    obtain ⟨x, y, e⟩ := ih (fun z hz => hu z (by simp [hz])) (!c)
    have hm : swap m n m = n := by simp [swap]
    have hn : swap m n n = m := by simp [swap]
    have hc := Nat.mul_comm m n
    rcases hu r (by simp) with h | h <;> cases c
    · refine ⟨x, y, ?_⟩
      simp only [h, hm, List.map_cons, write, total_append, total_replicate, digit,
        Bool.not_false, Bool.not_true, Nat.mul_add] at e ⊢
      omega
    · refine ⟨x + m, y + n, ?_⟩
      simp only [h, hm, List.map_cons, write, total_append, total_replicate, digit,
        Bool.not_false, Bool.not_true, Nat.add_mul, Nat.mul_add] at e ⊢
      omega
    · refine ⟨x + n, y + m, ?_⟩
      simp only [h, hn, List.map_cons, write, total_append, total_replicate, digit,
        Bool.not_false, Bool.not_true, Nat.add_mul, Nat.mul_add] at e ⊢
      omega
    · refine ⟨x, y, ?_⟩
      simp only [h, hn, List.map_cons, write, total_append, total_replicate, digit,
        Bool.not_false, Bool.not_true, Nat.mul_add] at e ⊢
      omega

/-- Generations 3 and 4, when the lie was in a run of the even digit `a`.

* Generation 3 has every digit and every run length swapped.
* So take any stretch `u` of generation 2. The place in generation 4 where its
  descendants end differs from the honest place by a multiple of `m + n`
  (counted from the start of generation 4 in each text). -/
theorem ghost (m n : Nat) (c₀ : Bool) (P T : List Nat) {a d : Nat}
    (ha : a % 2 = 0) (hd : d % 2 = 1) :
    ∃ c J,
      new m n c₀ 3 (P, T) = write m n c (new m n c₀ 2 (P, T))
      ∧ new m n c₀ 3 (P, T ++ List.replicate d a)
          = write m n (!c) ((new m n c₀ 2 (P, T)).map (swap m n)) ++ J
      ∧ ∀ u v, new m n c₀ 2 (P, T) = u ++ v → ∀ c₁ c₂,
          (write m n c₁ (write m n (!c) (u.map (swap m n)))).length % (m + n)
            = (write m n c₂ (write m n c u)).length % (m + n) := by
  have hI : (List.replicate d a).length % 2 = 1 := by rw [List.length_replicate]; exact hd
  obtain ⟨J₁, h₁, l₁⟩ := echo m n c₀ P T (List.replicate d a)
  obtain ⟨J₂, h₂⟩ := negative m n c₀ P T hI
  have eL : new m n c₀ 3 (P, T ++ List.replicate d a)
      = write m n (after c₀ (old m n c₀ 2 (P, T ++ List.replicate d a)).length)
          (new m n c₀ 2 (P, T ++ List.replicate d a)) := rfl
  have hlen : (old m n c₀ 2 (P, T ++ List.replicate d a)).length
      = (old m n c₀ 2 (P, T)).length + (d + d * a) := by
    have oL : old m n c₀ 2 (P, T ++ List.replicate d a)
        = (P ++ (T ++ List.replicate d a)) ++ new m n c₀ 1 (P, T ++ List.replicate d a) := rfl
    have oH : old m n c₀ 2 (P, T) = (P ++ T) ++ new m n c₀ 1 (P, T) := rfl
    rw [oL, oH, h₁]
    simp only [List.length_append, List.length_replicate, l₁, total_replicate]
    omega
  have hc : after c₀ (old m n c₀ 2 (P, T ++ List.replicate d a)).length
      = !(after c₀ (old m n c₀ 2 (P, T)).length) := by
    rw [hlen]
    apply after_odd_gap
    have h0 : d * a % 2 = 0 := by rw [Nat.mul_mod, ha, Nat.mul_zero, Nat.zero_mod]
    omega
  refine ⟨after c₀ (old m n c₀ 2 (P, T)).length,
    write m n (after (after c₀ (old m n c₀ 2 (P, T ++ List.replicate d a)).length)
      ((new m n c₀ 2 (P, T)).map (swap m n)).length) J₂, rfl, ?_, ?_⟩
  · rw [eL, h₂, write_append, hc]
  · intro u v huv c₁ c₂
    have ht : IsText m n (new m n c₀ 2 (P, T)) := isText_write _ _ _ _
    have hu : IsText m n u := fun x hx => ht x (by rw [huv]; simp [hx])
    obtain ⟨x, y, e⟩ := slip hu (after c₀ (old m n c₀ 2 (P, T)).length)
    rw [length_write, length_write]
    simpa only [Nat.add_mul_mod_self_right] using congrArg (· % (m + n)) e

/-! ### Sanity checks: the definitions really do produce the known texts -/

/-- Kolakoski: having read 1 2 it has written 1 2 2, so `[2]` is unread. -/
example : (old 1 2 true 7 ([1, 2], [2])).take 20
    = [1, 2, 2, 1, 1, 2, 1, 2, 2, 1, 2, 2, 1, 1, 2, 1, 1, 2, 2, 1] := by decide

/-- The {1,3} version: having read 1 3 it has written 1 3 3 3. -/
example : (old 1 3 true 4 ([1, 3], [3, 3])).take 20
    = [1, 3, 3, 3, 1, 1, 1, 3, 3, 3, 1, 3, 1, 3, 3, 3, 1, 1, 1, 3] := by decide

end OneLie

#print axioms OneLie.perfect_liar
#print axioms OneLie.one_lie_heals
#print axioms OneLie.negative
#print axioms OneLie.ghost
