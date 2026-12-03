import Latin.Defs

/-!
# Putting an answer together from small pieces

A checker gives each theorem a limited amount of work. `imb` of a large table is a long computation, and these
lemmas let an answer do it one row at a time: `part n r rest = v` for each row against the rows after it, each by
one evaluation, and `imb_cons` to add them up. `tools/make_answer.py` writes an answer of that form from a table.
-/

namespace Latin

theorem imb_nil (n : Nat) : imb n [] = 0 := rfl

/-- The pairs of a table are the pairs of its first row with the rows after it, and the pairs among those rows. -/
theorem imb_cons {n : Nat} {r : List Nat} {rs : List (List Nat)} {a b : Nat}
    (h₁ : part n r rs = a) (h₂ : imb n rs = b) : imb n (r :: rs) = Nat.add a b := by
  subst h₁; subst h₂; rfl

/-- A table that is a Latin square, with its `imb` worked out and equal to what the bound asks, shows `Attains n`. -/
theorem attains_intro {n : Nat} (t : List (List Nat)) {v : Nat} (hl : isLatin n t = true) (hv : imb n t = v)
    (hq : Nat.mul 3 v = Nat.mul (Nat.mul 4 n) (Nat.sub n 1)) : Attains n :=
  ⟨t, hl, by subst hv; exact hq⟩

end Latin
