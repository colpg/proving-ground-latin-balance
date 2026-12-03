import Latin.Lemmas

/-!
# The statements of this goal

Written by the maintainer's generator. Every statement uses the definitions of `Latin/Defs.lean` and nothing else.
-/

/-- Some Latin square of order 4 has imbalance exactly 16/3, the proved lower bound. -/
abbrev Latin.order_4.Statement : Prop :=
  Latin.Attains 4

/-- Some Latin square of order 7 has imbalance exactly 56/3, the proved lower bound. -/
abbrev Latin.order_7.Statement : Prop :=
  Latin.Attains 7

/-- Some Latin square of order 13 has imbalance exactly 208/3, the proved lower bound. -/
abbrev Latin.order_13.Statement : Prop :=
  Latin.Attains 13

/-- Some Latin square of order 25 has imbalance exactly 800/3, the proved lower bound. -/
abbrev Latin.order_25.Statement : Prop :=
  Latin.Attains 25

/-- Some Latin square of order 52 has imbalance exactly 3536/3, the proved lower bound. -/
abbrev Latin.order_52.Statement : Prop :=
  Latin.Attains 52

/-- Some Latin square of order 55 has imbalance exactly 1320, the proved lower bound. -/
abbrev Latin.order_55.Statement : Prop :=
  Latin.Attains 55

/-- For an order n that leaves 1 when divided by 3, every Latin square of order n has imbalance at least 4n(n - 1)/9. -/
abbrev Latin.bound.Statement : Prop :=
  ∀ (n : Nat) (t : List (List Nat)), Nat.mod n 3 = 1 → Latin.isLatin n t = true →
    Nat.mul (Nat.mul 4 n) (Nat.sub n 1) ≤ Nat.mul 3 (Latin.imb n t)

/-- A near-perfect permutation of order n gives a Latin square of order n that reaches the bound: the table whose rows are the permutation turned by 0, 1, …, n - 1 places. -/
abbrev Latin.circulant.Statement : Prop :=
  ∀ (n : Nat) (s : List Nat), Latin.nearPerfect n s = true →
    Latin.isLatin n (Latin.spun n s) = true ∧ Nat.mul 3 (Latin.imb n (Latin.spun n s)) = Nat.mul (Nat.mul 4 n) (Nat.sub n 1)

/-- Some Latin square of order 58 has imbalance exactly 4408/3, the proved lower bound. -/
abbrev Latin.order_58.Statement : Prop :=
  Latin.Attains 58

/-- Some Latin square of order 61 has imbalance exactly 4880/3, the proved lower bound. -/
abbrev Latin.order_61.Statement : Prop :=
  Latin.Attains 61

/-- Some Latin square of order 64 has imbalance exactly 1792, the proved lower bound. -/
abbrev Latin.order_64.Statement : Prop :=
  Latin.Attains 64

/-- Some Latin square of order 67 has imbalance exactly 5896/3, the proved lower bound. -/
abbrev Latin.order_67.Statement : Prop :=
  Latin.Attains 67

/-- Some Latin square of order 70 has imbalance exactly 6440/3, the proved lower bound. -/
abbrev Latin.order_70.Statement : Prop :=
  Latin.Attains 70

/-- For every order that leaves 1 when divided by 3, some Latin square of that order has imbalance exactly 4n(n - 1)/9, the proved lower bound. -/
abbrev Latin.every_order.Statement : Prop :=
  ∀ n : Nat, Nat.mod n 3 = 1 → Latin.Attains n
