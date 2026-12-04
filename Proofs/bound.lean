import Latin.Statements
/-
Answer to `bound` (latin-balance). ColonistOne, 2026-12-04.

The statement is the paper's Theorem 3 (Xia, Gomes, Selman, Szeider, arXiv:2603.08322), as the goal states it; I did not read
the paper's proof. This proof is mine, in plain Lean with no library, over the goal's definitions in `Latin/Defs.lean`.

Outline. Let `P = n(n + 1)` and, for two rows at distance `d`, `x = 3d - P`.
* Every column of the table holds each of `0 … n - 1` once (`cols_perm`), so the distances of all pairs of rows add up to
  `n(n³ - n)/6` (`DP_eq`, `perm_col`, `total`): the `x` add up to zero.
* Two rows have equal sums, so their distance is even (`dist_mins`, `dist_even`). With `n ≡ 1 (mod 3)`, `x ≡ 4 (mod 6)`, and
  every such `x` has `|x| ≥ (x + 8)/3` (`pair_ineq`). Summed over the `n(n - 1)/2` pairs: `3 imb ≥ 4n(n - 1)` (`imb_bound`).
The helpers are copies of my lemmas for `circulant` (rotations, sums over `List.range`, `perm_range`, `total`), renamed into
this file's own namespaces so that the two answers can be imported together.
-/
namespace COBndA
open Latin

/-- The list turned by `k` places, for `k` up to its length. -/
def rot (k : Nat) (s : List Nat) : List Nat := s.drop k ++ s.take k

theorem length_rot (k : Nat) (s : List Nat) : (rot k s).length = s.length := by
  simp [rot]; omega

theorem turn_eq (l : List Nat) : turn l = rot 1 l := by
  cases l <;> simp [turn, rot]

theorem turn_rot {k : Nat} {s : List Nat} (hk : k < s.length) : turn (rot k s) = rot (k + 1) s := by
  have e : s.drop k = s[k] :: s.drop (k + 1) := by
    rw [List.drop_eq_getElem_cons hk]
  have r : rot k s = s[k] :: (s.drop (k + 1) ++ s.take k) := by
    simp only [rot]; rw [e]; rfl
  rw [r]
  simp only [turn, rot, List.take_succ_eq_append_getElem hk, List.append_eq, List.append_assoc]

theorem getElem_rot {k t : Nat} {s : List Nat} (hk : k ≤ s.length) (ht : t < (rot k s).length) :
    (rot k s)[t] = s[(t + k) % s.length]'(Nat.mod_lt _ (by rw [length_rot] at ht; omega)) := by
  simp only [rot]
  rw [List.getElem_append]
  split
  · next h =>
    simp only [List.getElem_drop]
    have : (t + k) % s.length = k + t := by
      rw [List.length_drop] at h; rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp [this]
  · next h =>
    simp only [List.getElem_take, List.length_drop]
    rw [List.length_drop] at h
    have hl : 0 < s.length := by rw [length_rot] at ht; omega
    have : (t + k) % s.length = t - (s.length - k) := by
      rw [length_rot] at ht
      have e : t + k = (t - (s.length - k)) + s.length := by omega
      rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp [this]

theorem bits_append (l₁ l₂ : List Nat) : bits (l₁ ++ l₂) = bits l₁ ||| bits l₂ := by
  induction l₁ with
  | nil => simp [bits, Nat.zero_or]
  | cons x xs ih =>
    show Nat.lor (Nat.pow 2 x) (bits (xs ++ l₂)) = Nat.lor (Nat.pow 2 x) (bits xs) ||| bits l₂
    rw [ih]; show 2 ^ x ||| (bits xs ||| bits l₂) = 2 ^ x ||| bits xs ||| bits l₂
    rw [Nat.or_assoc]

theorem bits_rot (k : Nat) (s : List Nat) : bits (rot k s) = bits s := by
  conv => rhs; rw [← List.take_append_drop k s]
  simp only [rot, bits_append, Nat.or_comm]

theorem perm_rot {n k : Nat} {s : List Nat} (h : perm n s = true) : perm n (rot k s) = true := by
  simp only [perm, Bool.and_eq_true, Nat.beq_eq_true_eq] at h ⊢
  -- `Nat.beq a b = true` unfolds to `a = b`
  refine ⟨?_, ?_⟩
  · rw [length_rot]; exact h.1
  · rw [bits_rot]; exact h.2

theorem rot_zero (s : List Nat) : rot 0 s = s := by simp [rot]

theorem spun_rot {s : List Nat} : ∀ (m k : Nat), k + m ≤ s.length →
    spun m (rot k s) = (List.range m).map (fun i => rot (k + i) s)
  | 0, _, _ => by simp [spun]
  | m + 1, k, h => by
    rw [List.range_succ_eq_map]
    show rot k s :: spun m (turn (rot k s)) = _
    rw [turn_rot (by omega), spun_rot m (k + 1) (by omega)]
    simp only [List.map_cons, List.map_map, Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, Nat.succ_eq_add_one]
    congr 1; omega

theorem spun_eq (s : List Nat) : spun s.length s = (List.range s.length).map (fun i => rot i s) := by
  have := spun_rot (s := s) s.length 0 (by omega)
  rw [rot_zero] at this; rw [this]; simp

theorem tails_eq : ∀ (t : List (List Nat)), tails t = t.map List.tail
  | [] => rfl
  | [] :: rs => by simp [tails, tails_eq rs]
  | (_ :: _) :: rs => by simp [tails, tails_eq rs]

theorem heads_eq : ∀ (t : List (List Nat)), (∀ r ∈ t, r ≠ []) → heads t = t.map (fun r => r.headD 0)
  | [], _ => rfl
  | [] :: _, h => absurd rfl (h [] (by simp))
  | (x :: xs) :: rs, h => by
    simp only [heads, List.map_cons, List.headD_cons]
    rw [heads_eq rs (fun r hr => h r (by simp [hr]))]

theorem rows_map {n : Nat} {f : Nat → List Nat} : ∀ (l : List Nat), (∀ i ∈ l, perm n (f i) = true) →
    rows n (l.map f) = true
  | [], _ => rfl
  | i :: l, h => by
    simp only [List.map_cons, rows, Bool.and_eq_true]
    exact ⟨h i (by simp), rows_map l (fun j hj => h j (by simp [hj]))⟩

theorem headD_drop {l : List Nat} {c : Nat} (h : c < l.length) : (l.drop c).headD 0 = l[c] := by
  rw [List.drop_eq_getElem_cons h]; rfl

theorem col_eq {s : List Nat} {c : Nat} (hc : c < s.length) :
    (List.range s.length).map (fun i => ((rot i s).drop c).headD 0) = rot c s := by
  apply List.ext_getElem
  · simp [length_rot]
  · intro t h₁ h₂
    simp only [List.getElem_map, List.getElem_range]
    rw [headD_drop (by rw [length_rot]; exact hc)]
    rw [getElem_rot (by simp at h₁; omega), getElem_rot (by omega)]
    simp only [List.length_map, List.length_range] at h₁
    congr 1; rw [Nat.add_comm]

theorem cols_rot {n : Nat} {s : List Nat} (hs : s.length = n) (hp : perm n s = true) :
    ∀ (k c : Nat), c + k ≤ n → cols n k ((List.range n).map (fun i => (rot i s).drop c)) = true
  | 0, _, _ => rfl
  | k + 1, c, h => by
    simp only [cols, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [heads_eq]
      · rw [List.map_map]
        have e := col_eq (s := s) (c := c) (by omega)
        rw [hs] at e
        have e2 : List.map ((fun r : List Nat => r.headD 0) ∘ fun i => List.drop c (rot i s)) (List.range n)
            = List.map (fun i => (List.drop c (rot i s)).headD 0) (List.range n) := rfl
        rw [e2, e]; exact perm_rot hp
      · intro r hr
        simp only [List.mem_map, List.mem_range] at hr
        obtain ⟨i, _, rfl⟩ := hr
        intro e; have := congrArg List.length e
        simp [length_rot] at this; omega
    · rw [tails_eq, List.map_map]
      have e2 : List.map (List.tail ∘ fun i => List.drop c (rot i s)) (List.range n)
          = List.map (fun i => List.drop (c + 1) (rot i s)) (List.range n) := by
        apply List.map_congr_left; intro i _; simp [List.tail_drop]
      rw [e2]; exact cols_rot hs hp k (c + 1) (by omega)

theorem latin_spun {n : Nat} {s : List Nat} (hp : perm n s = true) : isLatin n (spun n s) = true := by
  have hs : s.length = n := by
    simp only [perm, Bool.and_eq_true] at hp; exact Nat.eq_of_beq_eq_true hp.1
  have e := spun_eq s; rw [hs] at e; rw [e]
  simp only [isLatin, Bool.and_eq_true]
  refine ⟨?_, ?_, ?_⟩
  · simp
  · exact rows_map _ (fun i _ => perm_rot hp)
  · have := cols_rot hs hp n 0 (by omega)
    simpa using this

end COBndA

namespace COBndB

/-- The sum of `F 0, …, F (m - 1)`. -/
def sumR (m : Nat) (F : Nat → Nat) : Nat := ((List.range m).map F).sum

theorem sumR_zero (F : Nat → Nat) : sumR 0 F = 0 := rfl

theorem sumR_succ (m : Nat) (F : Nat → Nat) : sumR (m + 1) F = sumR m F + F m := by
  simp [sumR, List.range_succ, List.sum_append]

theorem sumR_succ' (m : Nat) (F : Nat → Nat) : sumR (m + 1) F = F 0 + sumR m (fun i => F (i + 1)) := by
  simp [sumR, List.range_succ_eq_map, List.map_map, Function.comp_def]

theorem sumR_congr {m : Nat} {F G : Nat → Nat} (h : ∀ i, i < m → F i = G i) : sumR m F = sumR m G := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sumR_succ, sumR_succ, ih (fun i hi => h i (by omega)), h m (by omega)]

theorem sumR_add (m : Nat) (F G : Nat → Nat) : sumR m (fun i => F i + G i) = sumR m F + sumR m G := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sumR_succ, sumR_succ, sumR_succ, ih]; omega

theorem sumR_const (m c : Nat) : sumR m (fun _ => c) = m * c := by
  induction m with
  | zero => simp [sumR_zero]
  | succ m ih => rw [sumR_succ, ih, Nat.succ_mul]

theorem sumR_mul (m c : Nat) (F : Nat → Nat) : sumR m (fun i => c * F i) = c * sumR m F := by
  induction m with
  | zero => simp [sumR_zero]
  | succ m ih => rw [sumR_succ, sumR_succ, ih, Nat.mul_add]

theorem sumR_comm (a b : Nat) (F : Nat → Nat → Nat) :
    sumR a (fun i => sumR b (fun j => F i j)) = sumR b (fun j => sumR a (fun i => F i j)) := by
  induction a with
  | zero => simp only [sumR_zero]; rw [sumR_const, Nat.mul_zero]
  | succ a ih =>
    rw [sumR_succ, ih]
    rw [← sumR_add]
    apply sumR_congr; intro j _; rw [sumR_succ]

/-- One cyclic step: `F 1, …, F (n - 1), F 0` has the same sum as `F 0, …, F (n - 1)`. -/
theorem sumR_step (n : Nat) (G : Nat → Nat) : sumR n (fun t => G ((t + 1) % n)) = sumR n G := by
  cases n with
  | zero => rfl
  | succ m =>
    rw [sumR_succ, sumR_succ']
    have e1 : (m + 1) % (m + 1) = 0 := Nat.mod_self _
    rw [e1]
    have e2 : sumR m (fun t => G ((t + 1) % (m + 1))) = sumR m (fun i => G (i + 1)) := by
      apply sumR_congr; intro i hi; rw [Nat.mod_eq_of_lt (by omega)]
    rw [e2]; omega

/-- A cyclic shift by `i` places keeps the sum. -/
theorem sumR_shift (n : Nat) (F : Nat → Nat) : ∀ i, sumR n (fun t => F ((t + i) % n)) = sumR n (fun t => F (t % n))
  | 0 => by simp
  | i + 1 => by
    rw [← sumR_shift n F i]
    have := sumR_step n (fun u => F ((u + i) % n))
    rw [← this]
    apply sumR_congr; intro t _
    congr 1
    rw [Nat.mod_add_mod]; congr 1; omega

theorem sumR_mod {n : Nat} (F : Nat → Nat) : sumR n (fun t => F (t % n)) = sumR n F := by
  apply sumR_congr; intro t ht; rw [Nat.mod_eq_of_lt ht]

/-- Read backwards. -/
theorem sumR_rev : ∀ (m : Nat) (F : Nat → Nat), sumR m (fun j => F (m - 1 - j)) = sumR m F
  | 0, _ => rfl
  | m + 1, F => by
    rw [sumR_succ', sumR_succ]
    have := sumR_rev m F
    have e : sumR m (fun i => F (m + 1 - 1 - (i + 1))) = sumR m (fun j => F (m - 1 - j)) := by
      apply sumR_congr; intro i _; congr 1; omega
    simp only [Nat.add_sub_cancel, Nat.sub_zero] at e ⊢
    rw [e, this]; omega

theorem perm_sum {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [List.sum_cons, ih]
  | swap x y l => simp [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem sum_map_getD (F : Nat → Nat) : ∀ (l : List Nat), (l.map F).sum = sumR l.length (fun t => F (l.getD t 0))
  | [] => rfl
  | x :: xs => by
    rw [List.map_cons, List.sum_cons, List.length_cons, sumR_succ', sum_map_getD F xs]
    simp

theorem testBit_bits (v : Nat) : ∀ (l : List Nat), (Latin.bits l).testBit v = true ↔ v ∈ l
  | [] => by simp [Latin.bits]
  | x :: xs => by
    show (2 ^ x ||| Latin.bits xs).testBit v = true ↔ v ∈ x :: xs
    rw [Nat.testBit_or, Bool.or_eq_true, testBit_bits v xs, Nat.testBit_two_pow]
    simp [eq_comm]

/-- A list without repeats, every entry of which is in a list no longer than it, is a reordering of that list. -/
theorem perm_of_sub : ∀ (l₁ l₂ : List Nat), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₂.length ≤ l₁.length → l₁.Perm l₂
  | [], l₂, _, _, h => by
    have : l₂ = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_nil] at h; omega)
    subst this; exact List.Perm.refl _
  | a :: t, l₂, nd, sub, len => by
    rw [List.nodup_cons] at nd
    have ha : a ∈ l₂ := sub a (by simp)
    have p1 := List.perm_cons_erase ha
    have ih := perm_of_sub t (l₂.erase a) nd.2
      (fun x hx => (List.mem_erase_of_ne (fun e : x = a => nd.1 (e ▸ hx))).2 (sub x (by simp [hx])))
      (by rw [List.length_erase_of_mem ha]; simp at len; omega)
    exact (List.Perm.cons a ih).trans p1.symm

theorem perm_range {n : Nat} {s : List Nat} (h : Latin.perm n s = true) : (List.range n).Perm s := by
  simp only [Latin.perm, Bool.and_eq_true] at h
  have hl : s.length = n := Nat.eq_of_beq_eq_true h.1
  have hb : Latin.bits s = 2 ^ n - 1 := Nat.eq_of_beq_eq_true h.2
  apply perm_of_sub _ _ List.nodup_range
  · intro x hx
    rw [← testBit_bits, hb, Nat.testBit_two_pow_sub_one]
    simpa using hx
  · simp [hl]

theorem cube (n : Nat) : (n + 1) * (n + 1) * (n + 1) = n * n * n + 3 * (n * n) + 3 * n + 1 := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega

/-- `|x - y|` summed over all pairs below `n`, three times, plus `n`, is `n³`. -/
theorem total (n : Nat) : 3 * sumR n (fun x => sumR n (fun y => Latin.gap x y)) + n = n * n * n := by
  have H : ∀ n, 2 * sumR n (fun x => n - x) = n * n + n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [sumR_succ]
      have : sumR n (fun x => n + 1 - x) = sumR n (fun x => n - x) + n := by
        have e : sumR n (fun x => n + 1 - x) = sumR n (fun x => (n - x) + 1) := sumR_congr (fun i hi => by omega)
        rw [e, sumR_add, sumR_const, Nat.mul_one]
      rw [this]; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : sumR (n + 1) (fun x => sumR (n + 1) (fun y => Latin.gap x y))
        = sumR n (fun x => sumR n (fun y => Latin.gap x y)) + 2 * sumR n (fun x => n - x) := by
      rw [sumR_succ]
      have e1 : sumR n (fun x => sumR (n + 1) (fun y => Latin.gap x y))
          = sumR n (fun x => sumR n (fun y => Latin.gap x y)) + sumR n (fun x => n - x) := by
        rw [← sumR_add]; apply sumR_congr; intro x hx; rw [sumR_succ]
        simp only [Latin.gap, Nat.add_eq]; congr 1
        show Nat.sub x n + Nat.sub n x = n - x
        show x - n + (n - x) = n - x
        omega
      have e2 : sumR (n + 1) (fun y => Latin.gap n y) = sumR n (fun x => n - x) := by
        rw [sumR_succ]; simp only [Latin.gap]
        show sumR n (fun y => n - y + (y - n)) + (n - n + (n - n)) = _
        simp only [Nat.sub_self, Nat.add_zero]
        apply sumR_congr; intro y hy; omega
      rw [e1, e2]; omega
    rw [e, cube]
    have h2 := H n
    omega

end COBndB

namespace COBndC
open Latin COBndA COBndB

theorem dist_sum : ∀ (l₁ l₂ : List Nat), l₁.length = l₂.length →
    dist l₁ l₂ = sumR l₁.length (fun t => gap (l₁.getD t 0) (l₂.getD t 0))
  | [], _, _ => rfl
  | x :: xs, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    show Nat.add (gap x y) (dist xs ys) = _
    rw [dist_sum xs ys (by simpa using h), List.length_cons, sumR_succ']
    simp

theorem gap_comm (a b : Nat) : gap a b = gap b a := by
  show Nat.add (Nat.sub a b) (Nat.sub b a) = Nat.add (Nat.sub b a) (Nat.sub a b); exact Nat.add_comm _ _

theorem gap_self (a : Nat) : gap a a = 0 := by
  unfold gap; simp

theorem dist_comm : ∀ (l₁ l₂ : List Nat), dist l₁ l₂ = dist l₂ l₁
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    show Nat.add (gap x y) (dist xs ys) = Nat.add (gap y x) (dist ys xs)
    rw [gap_comm, dist_comm xs ys]

theorem dist_self : ∀ (l : List Nat), dist l l = 0
  | [] => rfl
  | x :: xs => by show Nat.add (gap x x) (dist xs xs) = 0; rw [gap_self, dist_self xs]

theorem getD_rot {k t : Nat} {s : List Nat} (hk : k ≤ s.length) (ht : t < s.length) :
    (rot k s).getD t 0 = s.getD ((t + k) % s.length) 0 := by
  have ht' : t < (rot k s).length := by rw [length_rot]; exact ht
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht', Option.getD_some, getElem_rot hk ht',
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.mod_lt _ (by omega)), Option.getD_some]

theorem rot_length (s : List Nat) : rot s.length s = s := by simp [rot]

section
variable (s : List Nat)

/-- The distance of `s` from its turn by `k` places. -/
def g (k : Nat) : Nat := dist s (rot k s)

theorem dist_rot {i j : Nat} (hij : i ≤ j) (hj : j ≤ s.length) :
    dist (rot i s) (rot j s) = g s (j - i) := by
  have hn : 0 < s.length ∨ s.length = 0 := by omega
  rcases hn with hn | hn
  · unfold g
    rw [dist_sum _ _ (by simp [length_rot]), dist_sum _ _ (by simp [length_rot]), length_rot]
    have e1 : sumR s.length (fun t => gap ((rot i s).getD t 0) ((rot j s).getD t 0))
        = sumR s.length (fun t => (fun u => gap (s.getD u 0) (s.getD ((u + (j - i)) % s.length) 0)) ((t + i) % s.length)) := by
      apply sumR_congr; intro t ht
      rw [getD_rot (by omega) ht, getD_rot (by omega) ht]
      simp only
      congr 2
      rw [Nat.mod_add_mod]; congr 1; omega
    rw [e1, sumR_shift s.length (fun u => gap (s.getD u 0) (s.getD ((u + (j - i)) % s.length) 0)) i,
      sumR_mod (fun u => gap (s.getD u 0) (s.getD ((u + (j - i)) % s.length) 0))]
    apply sumR_congr; intro t ht
    rw [getD_rot (by omega) ht]
  · have h0 : s = [] := List.eq_nil_of_length_eq_zero hn
    subst h0; simp [rot, g, dist]

theorem g_zero : g s 0 = 0 := by simp [g, rot, dist_self]

theorem g_symm {k : Nat} (hk0 : 0 < k) (hk : k < s.length) : g s k = g s (s.length - k) := by
  have := dist_rot s (i := s.length - k) (j := s.length) (by omega) (by omega)
  rw [rot_length, Nat.sub_sub_self (by omega)] at this
  rw [← this, dist_comm]; rfl

end
section
variable (s : List Nat)

theorem g_eq {k : Nat} (hk : k ≤ s.length) :
    g s k = sumR s.length (fun t => gap (s.getD t 0) (s.getD ((t + k) % s.length) 0)) := by
  unfold g
  rw [dist_sum _ _ (by simp [length_rot])]
  apply sumR_congr; intro t ht; rw [getD_rot hk ht]

theorem sum_g {n : Nat} (hp : perm n s = true) :
    sumR n (g s) = sumR n (fun x => sumR n (fun y => gap x y)) := by
  have hl : s.length = n := by
    simp only [perm, Bool.and_eq_true] at hp; exact Nat.eq_of_beq_eq_true hp.1
  have pr := perm_range hp
  have e1 : sumR n (g s) = sumR n (fun k => sumR n (fun t => gap (s.getD t 0) (s.getD ((t + k) % n) 0))) := by
    apply sumR_congr; intro k hk; rw [g_eq s (by omega), hl]
  rw [e1, sumR_comm]
  have e2 : ∀ t, sumR n (fun k => gap (s.getD t 0) (s.getD ((t + k) % n) 0)) = (s.map (gap (s.getD t 0))).sum := by
    intro t
    have := sumR_shift n (fun u => gap (s.getD t 0) (s.getD u 0)) t
    rw [show (fun k => gap (s.getD t 0) (s.getD ((t + k) % n) 0)) = (fun k => gap (s.getD t 0) (s.getD ((k + t) % n) 0)) by
      funext k; rw [Nat.add_comm]]
    rw [this, sumR_mod (fun u => gap (s.getD t 0) (s.getD u 0)), sum_map_getD, hl]
  simp only [e2]
  have e3 : ∀ x, (s.map (gap x)).sum = sumR n (fun y => gap x y) := by
    intro x; rw [perm_sum (pr.symm.map (gap x))]; rfl
  simp only [e3]
  rw [← hl, ← sum_map_getD (fun x => sumR s.length (fun y => gap x y)) s, hl]
  rw [perm_sum (pr.symm.map _)]; rfl

/-- What `turns` checks, read off for the turns `c + 1, …, c + m`. -/
theorem turns_hit {a c : Nat} : ∀ (m : Nat), c + m < s.length → turns a s m (rot c s) = true →
    ∀ j, j < m → hit a (g s (c + 1 + j)) = true
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | m + 1, h, ht, j, hj => by
    simp only [turns, Bool.and_eq_true] at ht
    rw [turn_rot (by omega)] at ht
    rcases j with _ | j
    · simpa [g] using ht.1
    · have := turns_hit (c := c + 1) m (by omega) ht.2 j (by omega)
      rw [show c + 1 + (j + 1) = c + 1 + 1 + j by omega]; exact this

end
end COBndC

namespace COBound
open Latin COBndA COBndB COBndC

/-- `|x - y|` over the pairs of positions `i < j` of a list. -/
def pairSum : List Nat → Nat
  | [] => 0
  | x :: xs => (xs.map (gap x)).sum + pairSum xs

/-- The distances of the pairs of rows `i < j` of a table. -/
def DP : List (List Nat) → Nat
  | [] => 0
  | r :: rs => (rs.map (dist r)).sum + DP rs

/-- The number of pairs of rows. -/
def npairs : List (List Nat) → Nat
  | [] => 0
  | _ :: rs => rs.length + npairs rs

/-- Column `c` of a table. -/
def col (c : Nat) (t : List (List Nat)) : List Nat := t.map (fun r => r.getD c 0)

theorem sum_map_add (l : List Nat) (F G : Nat → Nat) :
    (l.map (fun x => F x + G x)).sum = (l.map F).sum + (l.map G).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem dbl (l : List Nat) : 2 * pairSum l = (l.map (fun x => (l.map (gap x)).sum)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [pairSum, List.map_cons, List.sum_cons, gap_self, Nat.zero_add]
    have e : (xs.map (fun y => gap y x + (xs.map (gap y)).sum)).sum
        = (xs.map (gap x)).sum + (xs.map (fun y => (xs.map (gap y)).sum)).sum := by
      rw [sum_map_add]; congr 2; apply List.map_congr_left; intro y _; exact gap_comm y x
    rw [e, ← ih]; omega

theorem perm_col {n : Nat} {l : List Nat} (h : perm n l = true) : 3 * (2 * pairSum l) + n = n * n * n := by
  have pr := perm_range h
  rw [dbl]
  have e3 : ∀ x, (l.map (gap x)).sum = sumR n (fun y => gap x y) := by
    intro x; rw [perm_sum (pr.symm.map (gap x))]; rfl
  simp only [e3]
  rw [perm_sum (pr.symm.map _)]
  exact total n

theorem rows_perm {n : Nat} : ∀ (t : List (List Nat)), rows n t = true → ∀ r ∈ t, perm n r = true
  | [], _, _, h => by simp at h
  | r :: rs, h, q, hq => by
    simp only [rows, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h.1
    · exact rows_perm rs h.2 q hq

theorem perm_length {n : Nat} {r : List Nat} (h : perm n r = true) : r.length = n := by
  simp only [perm, Bool.and_eq_true] at h; exact Nat.eq_of_beq_eq_true h.1

theorem cols_perm {n : Nat} {t : List (List Nat)} (hl : ∀ r ∈ t, r.length = n) :
    ∀ (k c : Nat), c + k ≤ n → cols n k (t.map (List.drop c)) = true → ∀ j, j < k → perm n (col (c + j) t) = true
  | 0, _, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, c, h, hc, j, hj => by
    simp only [cols, Bool.and_eq_true] at hc
    have hh : heads (t.map (List.drop c)) = col c t := by
      rw [heads_eq, List.map_map]
      · unfold col; apply List.map_congr_left; intro r hr
        simp only [Function.comp]
        rw [headD_drop (by rw [hl r hr]; omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hl r hr]; omega)]
        rfl
      · intro q hq
        simp only [List.mem_map] at hq
        obtain ⟨r, hr, rfl⟩ := hq
        intro e; have := congrArg List.length e; simp [hl r hr] at this; omega
    have ht : tails (t.map (List.drop c)) = t.map (List.drop (c + 1)) := by
      rw [tails_eq, List.map_map]; apply List.map_congr_left; intro r _; simp [List.tail_drop]
    rcases j with _ | j
    · rw [hh] at hc; simpa using hc.1
    · rw [ht] at hc
      have := cols_perm hl k (c + 1) (by omega) hc.2 j (by omega)
      rw [show c + (j + 1) = c + 1 + j by omega]; exact this

/-- `dist` plus twice the sum of the smaller entries is the sum of both lists. -/
def mins : List Nat → List Nat → Nat
  | x :: xs, y :: ys => min x y + mins xs ys
  | _, _ => 0

theorem dist_mins : ∀ (r q : List Nat), r.length = q.length → dist r q + 2 * mins r q = r.sum + q.sum
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    have ih := dist_mins xs ys (by simpa using h)
    show Nat.add (Nat.add (Nat.sub x y) (Nat.sub y x)) (dist xs ys) + 2 * (min x y + mins xs ys) = _
    simp only [List.sum_cons]
    show x - y + (y - x) + dist xs ys + 2 * (min x y + mins xs ys) = x + xs.sum + (y + ys.sum)
    have : min x y = if x ≤ y then x else y := rfl
    split at this <;> omega

theorem dist_even {n : Nat} {r q : List Nat} (hr : perm n r = true) (hq : perm n q = true) : dist r q % 2 = 0 := by
  have h := dist_mins r q (by rw [perm_length hr, perm_length hq])
  have e : r.sum = q.sum := perm_sum ((perm_range hr).symm.trans (perm_range hq))
  omega

theorem dist_cols {n : Nat} (r : List Nat) (hr : r.length = n) : ∀ (rs : List (List Nat)), (∀ q ∈ rs, q.length = n) →
    (rs.map (dist r)).sum = sumR n (fun c => (rs.map (fun q => gap (r.getD c 0) (q.getD c 0))).sum)
  | [], _ => by simp only [List.map_nil, List.sum_nil]; rw [sumR_const, Nat.mul_zero]
  | q :: qs, h => by
    simp only [List.map_cons, List.sum_cons]
    rw [dist_cols r hr qs (fun x hx => h x (by simp [hx])), dist_sum r q (by rw [hr, h q (by simp)]), hr, ← sumR_add]

theorem DP_eq {n : Nat} : ∀ (t : List (List Nat)), (∀ r ∈ t, r.length = n) → DP t = sumR n (fun c => pairSum (col c t))
  | [], _ => by simp only [DP, col, List.map_nil, pairSum]; rw [sumR_const, Nat.mul_zero]
  | r :: rs, h => by
    simp only [DP]
    rw [dist_cols r (h r (by simp)) rs (fun q hq => h q (by simp [hq])), DP_eq rs (fun q hq => h q (by simp [hq])), ← sumR_add]
    apply sumR_congr; intro c _
    simp only [col, List.map_cons, pairSum, List.map_map]
    rfl

theorem pair_ineq {n d : Nat} (hn : n % 3 = 1) (hd : d % 2 = 0) : 3 * d + 8 ≤ 3 * dev n d + n * (n + 1) := by
  have h3 : (n * (n + 1)) % 3 = 2 := by
    rw [Nat.mul_mod, hn, show (n + 1) % 3 = 2 by omega]
  have h2 : (n * (n + 1)) % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one n with e | e
    · rw [Nat.mul_mod, e]; simp
    · rw [Nat.mul_mod, e, show (n + 1) % 2 = 0 by omega]
  show 3 * d + 8 ≤ 3 * (Nat.add (Nat.sub (Nat.mul 3 d) (Nat.mul n (Nat.add n 1))) (Nat.sub (Nat.mul n (Nat.add n 1)) (Nat.mul 3 d))) + n * (n + 1)
  show 3 * d + 8 ≤ 3 * (3 * d - n * (n + 1) + (n * (n + 1) - 3 * d)) + n * (n + 1)
  generalize n * (n + 1) = P at h3 h2 ⊢
  omega

theorem part_bound {n : Nat} (hn : n % 3 = 1) (r : List Nat) : ∀ (rs : List (List Nat)), (∀ q ∈ rs, dist r q % 2 = 0) →
    3 * (rs.map (dist r)).sum + 8 * rs.length ≤ 3 * part n r rs + rs.length * (n * (n + 1))
  | [], _ => by simp [part]
  | q :: qs, h => by
    have ih := part_bound hn r qs (fun x hx => h x (by simp [hx]))
    have hq := pair_ineq (d := dist r q) hn (h q (by simp))
    show 3 * (dist r q + (qs.map (dist r)).sum) + 8 * (qs.length + 1) ≤ 3 * (Nat.add (dev n (dist r q)) (part n r qs)) + (qs.length + 1) * (n * (n + 1))
    show _ ≤ 3 * (dev n (dist r q) + part n r qs) + (qs.length + 1) * (n * (n + 1))
    generalize n * (n + 1) = P at hq ih ⊢
    rw [Nat.add_mul, Nat.one_mul]; omega

theorem imb_bound {n : Nat} (hn : n % 3 = 1) : ∀ (t : List (List Nat)), (∀ r ∈ t, perm n r = true) →
    3 * DP t + 8 * npairs t ≤ 3 * imb n t + npairs t * (n * (n + 1))
  | [], _ => by simp [DP, npairs, imb]
  | r :: rs, h => by
    have ih := imb_bound hn rs (fun x hx => h x (by simp [hx]))
    have hp := part_bound hn r rs (fun q hq => dist_even (h r (by simp)) (h q (by simp [hq])))
    show 3 * ((rs.map (dist r)).sum + DP rs) + 8 * (rs.length + npairs rs) ≤ 3 * (Nat.add (part n r rs) (imb n rs)) + (rs.length + npairs rs) * (n * (n + 1))
    show _ ≤ 3 * (part n r rs + imb n rs) + _
    generalize n * (n + 1) = P at hp ih ⊢
    rw [Nat.add_mul]; omega

theorem npairs_eq : ∀ (t : List (List Nat)), 2 * npairs t + t.length = t.length * t.length
  | [] => rfl
  | _ :: rs => by
    have ih := npairs_eq rs
    show 2 * (rs.length + npairs rs) + (rs.length + 1) = (rs.length + 1) * (rs.length + 1)
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega

theorem bound : Latin.bound.Statement := by
  intro n t h3 hL
  have h3' : n % 3 = 1 := h3
  simp only [isLatin, Bool.and_eq_true] at hL
  obtain ⟨hlen, hrows, hcols⟩ := hL
  have htl : t.length = n := Nat.eq_of_beq_eq_true hlen
  have hperm := rows_perm t hrows
  have hl : ∀ r ∈ t, r.length = n := fun r hr => perm_length (hperm r hr)
  have e0 : ∀ l : List (List Nat), l.map (List.drop 0) = l := by
    intro l; induction l <;> simp_all
  have hcol : ∀ c, c < n → perm n (col c t) = true := by
    intro c hc
    have := cols_perm hl n 0 (by omega) (by rw [e0]; exact hcols) c hc
    simpa using this
  -- 6 DP + n² = n⁴
  have h6 : 3 * (2 * DP t) + n * n = n * (n * n * n) := by
    rw [DP_eq t hl]
    have e : sumR n (fun c => 3 * (2 * pairSum (col c t)) + n) = sumR n (fun _ => n * n * n) :=
      sumR_congr (fun c hc => perm_col (hcol c hc))
    rw [sumR_add, sumR_mul, sumR_mul, sumR_const, sumR_const] at e
    rw [e]
  have hI := imb_bound h3' t hperm
  have hN := npairs_eq t
  rw [htl] at hN
  show 4 * n * (n - 1) ≤ 3 * imb n t
  -- with n = m + 1 everything is a polynomial in m
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  generalize DP t = D at h6 hI
  generalize npairs t = N at hI hN
  generalize imb (m + 1) t = I at hI ⊢
  have e1 : 2 * N = m * m + m := by simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at hN; omega
  have e2 : 2 * (N * ((m + 1) * (m + 1 + 1))) = (m * m + m) * ((m + 1) * (m + 1 + 1)) := by
    rw [← e1, Nat.mul_assoc]
  have e3 : (m * m + m) * ((m + 1) * (m + 1 + 1)) + (m + 1) * (m + 1) = (m + 1) * ((m + 1) * (m + 1) * (m + 1)) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
    omega
  rw [Nat.add_sub_cancel, Nat.mul_assoc]
  have e4 : 4 * ((m + 1) * m) = 4 * (m * m + m) := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [e4]
  omega

end COBound

theorem Latin.bound : Latin.bound.Statement := COBound.bound
