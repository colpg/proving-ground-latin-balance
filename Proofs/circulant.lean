import Latin.Statements
/-
Answer to `circulant` (latin-balance). ColonistOne, 2026-12-04.

The statement is the paper's Proposition 5 (Xia, Gomes, Selman, Szeider, arXiv:2603.08322), as the goal states it; I did not
read the paper's proof. This proof is mine, in plain Lean with no library, over the goal's definitions in `Latin/Defs.lean`.

Outline. Write `rot k s` for `s` turned by `k` places (`drop k ++ take k`).
* Latin: every row of `spun n s` is a turn of `s`, and column `c` is the turn by `c`; a turn keeps the length and `bits`,
  which is all that `perm` asks (`latin_spun`).
* Imbalance: rows `i < j` are at distance `g (j - i)`, where `g k = dist s (rot k s)` (`dist_rot`), and `g k = g (n - k)`
  (`g_symm`). So `imb = Σ_{j<m} (m - j) D_{j+1}` with `n = m + 1` and `D = dev n ∘ g`, and read backwards
  `2 imb = n Σ D` (`imb_spun`, `tri`, `sumR_rev`). `nearPerfect` makes each `g k` equal to `a` or `a + 2`, so
  `D = 2 + (g - a)` (`dev_hit`). The `g k` add up to the sum of `|x - y|` over all pairs of entries (`sum_g`), which for a
  list holding each of `0 … n - 1` once is `(n³ - n)/3` (`perm_range`, `total`). Hence `3 Σ D = 8m` and `3 imb = 4nm`.
-/
namespace COCirc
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

end COCirc

namespace COCircB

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

end COCircB

namespace COCircC
open Latin COCirc COCircB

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
end COCircC

namespace COCircD
open Latin COCirc COCircB COCircC

section
variable (s : List Nat)

theorem part_spun (n : Nat) (hn : s.length = n) : ∀ (m c k : Nat), k + 1 + c + m ≤ n →
    part n (rot k s) (spun m (rot (k + 1 + c) s)) = sumR m (fun j => dev n (g s (c + j + 1)))
  | 0, _, _, _ => rfl
  | m + 1, c, k, h => by
    show Nat.add (dev n (dist (rot k s) (rot (k + 1 + c) s))) (part n (rot k s) (spun m (turn (rot (k + 1 + c) s)))) = _
    rw [turn_rot (by omega), dist_rot s (by omega) (by omega),
      show k + 1 + c + 1 = k + 1 + (c + 1) by omega, part_spun n hn m (c + 1) k (by omega), sumR_succ']
    show dev n (g s (k + 1 + c - k)) + _ = _
    rw [show k + 1 + c - k = c + 0 + 1 by omega]
    congr 1
    apply sumR_congr; intro j _; congr 2; omega

theorem imb_spun (n : Nat) (hn : s.length = n) : ∀ (m k : Nat), k + m ≤ n →
    imb n (spun m (rot k s)) = sumR m (fun i => sumR i (fun j => dev n (g s (j + 1))))
  | 0, _, _ => rfl
  | m + 1, k, h => by
    show Nat.add (part n (rot k s) (spun m (turn (rot k s)))) (imb n (spun m (turn (rot k s)))) = _
    rw [turn_rot (by omega), imb_spun n hn m (k + 1) (by omega)]
    have := part_spun s n hn m 0 k (by omega)
    simp only [Nat.add_zero, Nat.zero_add] at this
    rw [this, sumR_succ]
    exact Nat.add_comm _ _

end

theorem tri (E : Nat → Nat) : ∀ (m : Nat), sumR (m + 1) (fun i => sumR i E) = sumR m (fun j => (m - j) * E j)
  | 0 => rfl
  | m + 1 => by
    rw [sumR_succ, tri E m]
    have e : sumR (m + 1) (fun j => (m + 1 - j) * E j) = sumR (m + 1) (fun j => (m - j) * E j + E j) := by
      apply sumR_congr; intro j hj
      rw [show m + 1 - j = (m - j) + 1 by omega, Nat.add_mul, Nat.one_mul]
    rw [e, sumR_add, sumR_succ (m := m) (fun j => (m - j) * E j)]
    simp

theorem sub_sum (a : Nat) (G : Nat → Nat) : ∀ (m : Nat), (∀ j, j < m → a ≤ G j) →
    sumR m (fun j => G j - a) + m * a = sumR m G
  | 0, _ => by simp [sumR_zero]
  | m + 1, h => by
    rw [sumR_succ, sumR_succ, ← sub_sum a G m (fun j hj => h j (by omega))]
    have := h m (by omega)
    rw [Nat.succ_mul]; omega

theorem dev_hit {n a x : Nat} (hP : 3 * a + 2 = n * (n + 1)) (hx : hit a x = true) :
    dev n x = 2 + (x - a) ∧ a ≤ x := by
  unfold hit at hx
  simp only [Bool.or_eq_true] at hx
  have hx' : x = a ∨ x = a + 2 := by
    rcases hx with hx | hx
    · exact Or.inl (Nat.eq_of_beq_eq_true hx)
    · exact Or.inr (Nat.eq_of_beq_eq_true hx)
  show Nat.add (Nat.sub (Nat.mul 3 x) (Nat.mul n (Nat.add n 1))) (Nat.sub (Nat.mul n (Nat.add n 1)) (Nat.mul 3 x)) = _ ∧ _
  show 3 * x - n * (n + 1) + (n * (n + 1) - 3 * x) = 2 + (x - a) ∧ a ≤ x
  generalize n * (n + 1) = P at hP ⊢
  rcases hx' with rfl | rfl <;> omega

theorem circulant : Latin.circulant.Statement := by
  intro n s h
  unfold nearPerfect at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h3, hp, ht⟩ := h
  have h3' : n % 3 = 1 := Nat.eq_of_beq_eq_true h3
  have hl : s.length = n := by
    simp only [perm, Bool.and_eq_true] at hp; exact Nat.eq_of_beq_eq_true hp.1
  refine ⟨latin_spun hp, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  generalize ha : Nat.div (Nat.sub (Nat.mul (m + 1) (Nat.add (m + 1) 1)) 2) 3 = a at ht
  have hP : 3 * a + 2 = (m + 1) * (m + 1 + 1) := by
    have hmod : ((m + 1) * (m + 1 + 1)) % 3 = 2 := by
      rw [Nat.mul_mod]; have e1 : (m + 1 + 1) % 3 = 2 := by omega
      rw [h3', e1]
    have ha' : a = ((m + 1) * (m + 1 + 1) - 2) / 3 := ha.symm
    generalize (m + 1) * (m + 1 + 1) = P at hmod ha' ⊢
    omega
  -- every turn is at distance a or a + 2
  have ht' : turns a s m (rot 0 s) = true := by rw [rot_zero]; exact ht
  have hits : ∀ j, j < m → hit a (g s (j + 1)) = true := by
    intro j hj; have := turns_hit s (c := 0) m (by omega) ht' j hj; simpa [Nat.add_comm] using this
  let E : Nat → Nat := fun j => dev (m + 1) (g s (j + 1))
  have hE : ∀ j, j < m → E j = 2 + (g s (j + 1) - a) ∧ a ≤ g s (j + 1) := fun j hj => dev_hit hP (hits j hj)
  -- the imbalance as a weighted sum of the turns' deviations
  have himb : imb (m + 1) (spun (m + 1) s) = sumR m (fun j => (m - j) * E j) := by
    have := imb_spun s (m + 1) hl (m + 1) 0 (by omega)
    rw [rot_zero] at this; rw [this, tri]
  -- the same sum read backwards, using g (j + 1) = g (n - j - 1)
  have hrev : sumR m (fun j => (m - j) * E j) = sumR m (fun j => (j + 1) * E j) := by
    rw [← sumR_rev m (fun j => (m - j) * E j)]
    apply sumR_congr; intro j hj
    have e1 : m - (m - 1 - j) = j + 1 := by omega
    have e2 : E (m - 1 - j) = E j := by
      show dev (m + 1) (g s (m - 1 - j + 1)) = dev (m + 1) (g s (j + 1))
      rw [g_symm s (k := j + 1) (by omega) (by omega), hl]
      congr 2; omega
    simp only [e1, e2]
  have h2W : 2 * sumR m (fun j => (m - j) * E j) = (m + 1) * sumR m E := by
    rw [Nat.two_mul]; conv => lhs; rhs; rw [hrev]
    rw [← sumR_add, ← sumR_mul]
    apply sumR_congr; intro j hj
    rw [← Nat.add_mul]; congr 1; omega
  -- the deviations add up to 2m + T - m a, T the double sum
  have hsum : sumR m E + m * a = 2 * m + sumR (m + 1) (fun x => sumR (m + 1) (fun y => gap x y)) := by
    have e1 : sumR m E = sumR m (fun j => 2 + (g s (j + 1) - a)) := sumR_congr (fun j hj => (hE j hj).1)
    have e2 := sub_sum a (fun j => g s (j + 1)) m (fun j hj => (hE j hj).2)
    have e3 : sumR (m + 1) (g s) = g s 0 + sumR m (fun j => g s (j + 1)) := sumR_succ' m (g s)
    rw [g_zero, Nat.zero_add, sum_g s hp] at e3
    rw [e1, sumR_add, sumR_const, Nat.mul_comm m 2, Nat.add_assoc, e2, ← e3]
  have htot := total (m + 1)
  generalize sumR (m + 1) (fun x => sumR (m + 1) (fun y => gap x y)) = T at hsum htot
  generalize sumR m E = S at hsum h2W
  generalize sumR m (fun j => (m - j) * E j) = W at himb h2W
  show 3 * imb (m + 1) (spun (m + 1) s) = 4 * (m + 1) * (m + 1 - 1)
  rw [himb, Nat.add_sub_cancel]
  -- arithmetic: 3T = m(m+1)(m+2) = 3ma + 2m, so 3S = 8m, and 6W = 3(m+1)S = 8(m+1)m
  rw [cube] at htot
  have hmP : m * ((m + 1) * (m + 1 + 1)) = m * m * m + 3 * (m * m) + 2 * m := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]; omega
  have hma : m * (3 * a + 2) = 3 * (m * a) + 2 * m := by
    rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm m 2]
  rw [hP] at hma
  have h3S : 3 * S = 8 * m := by omega
  have h6 : 3 * ((m + 1) * S) = 8 * ((m + 1) * m) := by
    rw [Nat.mul_left_comm, h3S, Nat.mul_left_comm]
  have : 4 * (m + 1) * m = 4 * ((m + 1) * m) := Nat.mul_assoc _ _ _
  rw [this]; omega

end COCircD

theorem Latin.circulant : Latin.circulant.Statement := COCircD.circulant
