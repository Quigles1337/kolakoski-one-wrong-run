(* One lie in a self-describing text
   =================================

   The texts here use two digits, m and n, and list their own run lengths.
   With m = 1 and n = 2 this is the Kolakoski sequence 1 2 2 1 1 2 1 2 2 1 ...

   Somewhere, one run is given the wrong length. After that the text goes back
   to describing itself honestly. What happens to everything after the lie?

     perfect_liar   Lying about every run gives the honest text with its two
                    digits swapped.
     heals          If m and n have the same parity, the lie never spreads. Each
                    generation is the honest text, word for word, plus one patch.
     negative       If they have different parity, two generations after the lie
                    the text is the honest one with its digits swapped.
     ghost          If the lie was in a run of the even digit, then two further
                    generations on, the text is only ever out of step with the
                    honest one by a constant plus a multiple of m + n.

   Checked with Coq 8.18. No axioms: see the end of the file. *)

Require Import List Arith Lia Bool.
Import ListNotations.

Section OneLie.

Variables m n : nat.

(* ------------------------------------------------------------------ *)
(* Writing a text from its run lengths                                  *)
(* ------------------------------------------------------------------ *)

(* The digits alternate from run to run. A phase says whose turn it is:
   true writes m, false writes n. *)
Definition digit (c : bool) : nat := if c then m else n.

(* Swap the two digits. *)
Definition swap (x : nat) : nat := m + n - x.

(* Read a list of run lengths and write out the runs. *)
Fixpoint write (c : bool) (w : list nat) : list nat :=
  match w with
  | [] => []
  | r :: w' => repeat (digit c) r ++ write (negb c) w'
  end.

(* The phase once k runs have been written. *)
Definition after (c : bool) (k : nat) : bool :=
  if Nat.even k then c else negb c.

Definition is_text (w : list nat) : Prop := Forall (fun x => x = m \/ x = n) w.

Fixpoint total (w : list nat) : nat :=
  match w with
  | [] => 0
  | r :: w' => r + total w'
  end.

Lemma after_S : forall c k, after (negb c) k = after c (S k).
Proof.
  intros c k. unfold after. rewrite Nat.even_succ, <- Nat.negb_even.
  destruct (Nat.even k), c; reflexivity.
Qed.

Lemma after_add : forall c a b, after (after c a) b = after c (a + b).
Proof.
  intros c a b. unfold after. rewrite Nat.even_add.
  destruct (Nat.even a), (Nat.even b), c; reflexivity.
Qed.

Lemma after_same : forall c a b, Nat.even a = Nat.even b -> after c a = after c b.
Proof. intros c a b H. unfold after. rewrite H. reflexivity. Qed.

Lemma after_odd_gap : forall c a b,
  Nat.even b = false -> after c (a + b) = negb (after c a).
Proof.
  intros c a b H. unfold after. rewrite Nat.even_add, H.
  destruct (Nat.even a), c; reflexivity.
Qed.

(* The key fact: what a tail writes depends on what came before it only
   through the parity of how many runs came before. *)
Lemma write_app : forall u v c,
  write c (u ++ v) = write c u ++ write (after c (length u)) v.
Proof.
  induction u as [|r u IH]; intros v c; simpl.
  - reflexivity.
  - rewrite IH, app_assoc, after_S. reflexivity.
Qed.

Lemma length_write : forall w c, length (write c w) = total w.
Proof.
  induction w as [|r w IH]; intros c; simpl.
  - reflexivity.
  - rewrite app_length, repeat_length, IH. reflexivity.
Qed.

Lemma write_is_text : forall w c, is_text (write c w).
Proof.
  induction w as [|r w IH]; intros c; simpl.
  - constructor.
  - apply Forall_app. split; [|apply IH].
    apply Forall_forall. intros x Hx. apply repeat_spec in Hx. subst x.
    destruct c; simpl; auto.
Qed.

Lemma map_rep : forall (f : nat -> nat) x k, map f (repeat x k) = repeat (f x) k.
Proof. intros f x k. induction k; simpl; congruence. Qed.

Lemma swap_digit : forall c, swap (digit c) = digit (negb c).
Proof. intros []; unfold swap, digit; simpl; lia. Qed.

(* Start in the other phase and you write the same text with digits swapped. *)
Lemma write_negb : forall w c, write (negb c) w = map swap (write c w).
Proof.
  induction w as [|r w IH]; intros c; simpl.
  - reflexivity.
  - rewrite map_app, map_rep, swap_digit, IH. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The perfect liar                                                     *)
(* ------------------------------------------------------------------ *)

Definition prefix (s : nat -> nat) (k : nat) : list nat := map s (seq 0 k).

(* The runs of s are as long as s says they are. *)
Definition honest (c : bool) (s : nat -> nat) : Prop :=
  forall k, write c (prefix s k) = prefix s (total (prefix s k)).

(* Every run of s has the length s says it does not have. *)
Definition always_lies (c : bool) (s : nat -> nat) : Prop :=
  forall k, write c (map swap (prefix s k))
            = prefix s (total (map swap (prefix s k))).

Theorem perfect_liar : forall c s,
  (forall i, s i = m \/ s i = n) ->
  honest c s ->
  always_lies (negb c) (fun i => swap (s i)).
Proof.
  intros c s Hs H k.
  assert (E : map swap (prefix (fun i => swap (s i)) k) = prefix s k).
  { unfold prefix. rewrite map_map. apply map_ext. intro i.
    destruct (Hs i) as [-> | ->]; unfold swap; lia. }
  rewrite E, write_negb, H. unfold prefix. rewrite map_map. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Generations                                                          *)
(* ------------------------------------------------------------------ *)

(* A state is (what has been read, what is written but not yet read).
   One generation reads all the unread text and writes what it describes. *)
Variable c0 : bool.

Definition state : Type := (list nat * list nat)%type.

Definition gen (s : state) : state :=
  (fst s ++ snd s, write (after c0 (length (fst s))) (snd s)).

Fixpoint run (k : nat) (s : state) : state :=
  match k with
  | 0 => s
  | S k' => gen (run k' s)
  end.

Definition done (k : nat) (s : state) : list nat := fst (run k s).
Definition new (k : nat) (s : state) : list nat := snd (run k s).

Lemma done_S : forall k s, done (S k) s = done k s ++ new k s.
Proof. reflexivity. Qed.

Lemma new_S : forall k s, new (S k) s = write (after c0 (length (done k s))) (new k s).
Proof. reflexivity. Qed.

(* Where a lie enters. The text has read p ++ [m] and is honest so far, with T
   still unread. Saying n instead of m adds n - m copies of that run's digit.
   (The opposite lie, m instead of n, is the same picture with the roles of the
   honest and the lied text exchanged.) *)
Lemma the_lie : forall p T,
  m <= n ->
  write c0 (p ++ [m]) = (p ++ [m]) ++ T ->
  write c0 (p ++ [n])
    = (p ++ [m]) ++ (T ++ repeat (digit (after c0 (length p))) (n - m)).
Proof.
  intros p T Hmn H.
  assert (E : write c0 (p ++ [n])
              = write c0 (p ++ [m]) ++ repeat (digit (after c0 (length p))) (n - m)).
  { rewrite !write_app. simpl. rewrite !app_nil_r, <- app_assoc, <- repeat_app.
    f_equal. f_equal. lia. }
  rewrite E, H, <- app_assoc. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Same parity: the lie never spreads                                   *)
(* ------------------------------------------------------------------ *)

(* The first patch is whatever the lie added. Each later patch is what the
   previous patch describes. *)
Fixpoint patch (P T I : list nat) (k : nat) : list nat :=
  match k with
  | 0 => I
  | S k' => write (after c0 (length (done (S k') (P, T)))) (patch P T I k')
  end.

Lemma patch_is_text : forall P T I k, is_text I -> is_text (patch P T I k).
Proof. intros P T I [|k] H; simpl; [exact H | apply write_is_text]. Qed.

Lemma even_total : Nat.even m = Nat.even n ->
  forall w, is_text w -> Nat.even (length w) = true -> Nat.even (total w) = true.
Proof.
  intros Hmn w Hw Hlen.
  assert (E : Nat.even (total w) = Nat.even (m * length w)).
  { clear Hlen. induction Hw as [|x w Hx _ IH]; simpl.
    - rewrite Nat.mul_0_r. reflexivity.
    - rewrite Nat.mul_succ_r, !Nat.even_add, IH.
      assert (Ex : Nat.even x = Nat.even m) by (destruct Hx; subst; auto).
      rewrite Ex. destruct (Nat.even m), (Nat.even (m * length w)); reflexivity. }
  rewrite E, Nat.even_mul, Hlen, orb_true_r. reflexivity.
Qed.

Theorem heals : Nat.even m = Nat.even n ->
  forall P T I, is_text I -> Nat.even (length I) = true ->
  forall k,
    new k (P, T ++ I) = new k (P, T) ++ patch P T I k
    /\ Nat.even (length (patch P T I k)) = true
    /\ Nat.even (length (done k (P, T ++ I))) = Nat.even (length (done k (P, T))).
Proof.
  intros Hmn P T I HI Hlen k. induction k as [|k [IHn [IHp IHd]]].
  - repeat split; auto.
  - assert (Hd : Nat.even (length (done (S k) (P, T ++ I)))
                 = Nat.even (length (done (S k) (P, T)))).
    { rewrite !done_S, IHn, !app_length, !Nat.even_add, IHd, IHp.
      destruct (Nat.even (length (done k (P, T)))),
               (Nat.even (length (new k (P, T)))); reflexivity. }
    split; [|split].
    + rewrite !new_S, IHn, write_app, after_add.
      rewrite (after_same c0 _ _ IHd). f_equal.
      simpl patch. rewrite done_S, app_length. f_equal.
      apply after_same. rewrite !Nat.even_add, IHd. reflexivity.
    + simpl patch. rewrite length_write.
      apply even_total; auto. apply patch_is_text; auto.
    + exact Hd.
Qed.

(* ------------------------------------------------------------------ *)
(* Different parity: the lie takes over, on a schedule                  *)
(* ------------------------------------------------------------------ *)

(* Generation 1: still the honest text (it has only been pushed along). *)
Theorem echo : forall P T I, exists J,
  new 1 (P, T ++ I) = new 1 (P, T) ++ J /\ length J = total I.
Proof.
  intros P T I. exists (write (after (after c0 (length P)) (length T)) I). split.
  - rewrite !new_S. unfold done, new. simpl. apply write_app.
  - apply length_write.
Qed.

(* Generation 2: the honest text with its digits swapped. *)
Theorem negative : forall P T I, Nat.even (length I) = false -> exists J,
  new 2 (P, T ++ I) = map swap (new 2 (P, T)) ++ J.
Proof.
  intros P T I Hodd. destruct (echo P T I) as [J1 [E1 _]].
  rewrite (new_S 1), E1, write_app.
  eexists. f_equal. rewrite (new_S 1), <- write_negb. f_equal.
  rewrite !done_S. unfold done, new. simpl.
  rewrite app_assoc, (app_length _ I). apply after_odd_gap. exact Hodd.
Qed.

Lemma total_app : forall u v, total (u ++ v) = total u + total v.
Proof. induction u as [|x u IH]; intros v; simpl; [|rewrite IH]; lia. Qed.

Lemma total_repeat : forall x k, total (repeat x k) = x * k.
Proof. intros x k. induction k; simpl; [|rewrite IHk]; lia. Qed.

(* Swap every digit and every length, and the amount of text two generations
   down changes only by a multiple of m + n. The reason is
   (s - a)(s - b) = ab + s(s - a - b), with s = m + n. *)
Lemma slip : forall u c, is_text u -> exists x y,
  total (write (negb c) (map swap u)) + x * (m + n) = total (write c u) + y * (m + n).
Proof.
  intros u c H. revert c. induction H as [|r u Hr _ IH]; intros c; simpl.
  - exists 0, 0. reflexivity.
  - destruct (IH (negb c)) as [x [y E]].
    rewrite !total_app, !total_repeat.
    assert (Sm : swap m = n) by (unfold swap; lia).
    assert (Sn : swap n = m) by (unfold swap; lia).
    destruct Hr; subst r; destruct c; simpl in *; rewrite ?Sm, ?Sn.
    + exists (x + m), (y + n). nia.
    + exists x, y. nia.
    + exists x, y. nia.
    + exists (x + n), (y + m). nia.
Qed.

(* Generations 3 and 4, when the lie was in a run of the even digit a.
   - Generation 3 has every digit and every run length swapped.
   - So take any stretch u of generation 2. The place in generation 4 where its
     descendants end differs from the honest place by a multiple of m + n
     (counted from the start of generation 4 in each text). *)
Theorem ghost : forall P T a d,
  Nat.even a = true -> Nat.even d = false ->
  let H := (P, T) in
  let L := (P, T ++ repeat a d) in
  exists c J,
    new 3 H = write c (new 2 H)
    /\ new 3 L = write (negb c) (map swap (new 2 H)) ++ J
    /\ forall u v, new 2 H = u ++ v -> forall c1 c2,
         length (write c1 (write (negb c) (map swap u))) mod (m + n)
         = length (write c2 (write c u)) mod (m + n).
Proof.
  intros P T a d Ha Hd H L.
  assert (Hlen : Nat.even (length (repeat a d)) = false) by (rewrite repeat_length; exact Hd).
  destruct (echo P T (repeat a d)) as [J1 [E1 L1]].
  destruct (negative P T (repeat a d) Hlen) as [J2 E2].
  fold H in E1, E2. fold L in E1, E2.
  exists (after c0 (length (done 2 H))).
  eexists. split; [apply new_S|]. split.
  - rewrite (new_S 2 L), E2, write_app. f_equal. f_equal.
    rewrite (done_S 1 L), (done_S 1 H), E1, !app_length.
    rewrite (done_S 0 L), (done_S 0 H). unfold H, L, done, new. simpl.
    rewrite !app_length, L1, total_repeat, repeat_length.
    set (p := length P). set (t := length T).
    set (w := length (write (after c0 p) T)).
    replace (p + (t + d) + (w + a * d)) with ((p + t + w) + (d + a * d)) by lia.
    apply after_odd_gap. rewrite Nat.even_add, Nat.even_mul, Ha, Hd. reflexivity.
  - intros u v Huv c1 c2. rewrite !length_write.
    assert (Hu : is_text u).
    { assert (X : is_text (new 2 H)) by (rewrite new_S; apply write_is_text).
      rewrite Huv in X. apply Forall_app in X. tauto. }
    destruct (slip u (after c0 (length (done 2 H))) Hu) as [x [y E]].
    rewrite <- (Nat.Div0.mod_add (total (write (negb _) _)) x).
    rewrite E, Nat.Div0.mod_add. reflexivity.
Qed.

End OneLie.

(* ------------------------------------------------------------------ *)
(* Sanity checks: the definitions really do produce the known texts     *)
(* ------------------------------------------------------------------ *)

(* Kolakoski: having read 1 2 it has written 1 2 2, so [2] is unread. *)
Example kolakoski :
  firstn 20 (done 1 2 true 7 ([1;2], [2]))
  = [1;2;2;1;1;2;1;2;2;1;2;2;1;1;2;1;1;2;2;1].
Proof. reflexivity. Qed.

(* The {1,3} version: having read 1 3 it has written 1 3 3 3. *)
Example one_three :
  firstn 20 (done 1 3 true 4 ([1;3], [3;3]))
  = [1;3;3;3;1;1;1;3;3;3;1;3;1;3;3;3;1;1;1;3].
Proof. reflexivity. Qed.

Print Assumptions perfect_liar.
Print Assumptions heals.
Print Assumptions negative.
Print Assumptions ghost.
