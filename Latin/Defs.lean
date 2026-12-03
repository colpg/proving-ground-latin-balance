/-!
# Latin squares that are as evenly spread as they can be, and a check Lean's kernel can run

Plain Lean, no library.

A Latin square of order `n` has `n` rows and `n` columns, and each of the symbols `0 … n - 1` stands once in every
row and once in every column. For two rows, look at where each symbol stands in the one row and in the other, take
the difference of the two columns without its sign, and add these up over all symbols: that is the **distance** `d`
of the two rows. If the symbols were spread perfectly evenly, every pair of rows would have distance `n(n + 1)/3`.
The **imbalance** of the square is the sum, over all pairs of rows, of `|d - n(n + 1)/3|`.

Two choices of form, so that the kernel has little to do:

* **The square is given by its table of positions.** Row `r` of the table is the list whose entry `s` is the
  column in which symbol `s` stands in row `r` of the square. The table of positions of a Latin square is again a
  Latin square, and every Latin square is the table of positions of exactly one Latin square (read the table of
  positions of the table itself). So "some Latin square of order `n` has imbalance `x`" and "some table of positions
  of order `n` has imbalance `x`" say the same, and the distance of two rows is simply the sum of the differences,
  entry by entry, of two rows of the table.
* **Three times the imbalance is counted**, so that nothing is divided: `imb` adds up `|3·d - n(n + 1)|` over all
  pairs of rows. The imbalance is `imb / 3`.

For an order `n` that leaves 1 when divided by 3, no Latin square has imbalance below `4n(n - 1)/9` (H. Xia,
C. P. Gomes, B. Selman and S. Szeider, arXiv:2603.08322, Theorem 3). In the terms used here: `4n(n - 1) ≤ 3 · imb`.
`Attains n` says that some Latin square of order `n` reaches that bound exactly.

The functions are written with `Nat.add`, `Nat.beq` and the like, and not with the signs. Lean's kernel computes
those functions on numerals in one step, and a sign costs it several steps first. `Nat.add a b` is `a + b` by
definition, and so on: `Nat.sub` is subtraction that stops at zero, `Nat.mul`, `Nat.div` and `Nat.mod` are the
product, the quotient and the remainder, `Nat.pow` is the power, `Nat.beq a b` says whether `a = b`, and `Nat.lor`
is the bitwise or.
-/

namespace Latin

/-- The difference of two numbers without its sign. One of the two subtractions stops at zero. -/
def gap (a b : Nat) : Nat := Nat.add (Nat.sub a b) (Nat.sub b a)

/-- The sum of the differences, entry by entry, of two lists; it stops where the shorter list ends. -/
def dist : List Nat → List Nat → Nat
  | x :: xs, y :: ys => Nat.add (gap x y) (dist xs ys)
  | _, _ => 0

/-- The entries of a list as one number: bit `x` is set when `x` is an entry. -/
def bits : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.lor (Nat.pow 2 x) (bits xs)

/-- The list has exactly `n` entries and every number below `n` is among them, and no number from `n` on. So it holds
each of `0 … n - 1` exactly once. -/
def perm (n : Nat) (r : List Nat) : Bool :=
  and (Nat.beq (List.length r) n) (Nat.beq (bits r) (Nat.sub (Nat.pow 2 n) 1))

/-- Every list of the table holds each of `0 … n - 1` exactly once. -/
def rows (n : Nat) : List (List Nat) → Bool
  | [] => true
  | r :: rs => and (perm n r) (rows n rs)

/-- The first entry of every list that has one. -/
def heads : List (List Nat) → List Nat
  | [] => []
  | [] :: rs => heads rs
  | (x :: _) :: rs => x :: heads rs

/-- Every list without its first entry. -/
def tails : List (List Nat) → List (List Nat)
  | [] => []
  | [] :: rs => [] :: tails rs
  | (_ :: xs) :: rs => xs :: tails rs

/-- The first `k` columns of the table each hold each of `0 … n - 1` exactly once. -/
def cols (n : Nat) : Nat → List (List Nat) → Bool
  | 0, _ => true
  | k + 1, t => and (perm n (heads t)) (cols n k (tails t))

/-- The table is a Latin square of order `n`: `n` rows, and every row and every column holds each of `0 … n - 1`
exactly once. -/
def isLatin (n : Nat) (t : List (List Nat)) : Bool :=
  and (Nat.beq (List.length t) n) (and (rows n t) (cols n n t))

/-- `|3·d - n(n + 1)|`: three times how far a distance `d` is from the even spread. -/
def dev (n d : Nat) : Nat := gap (Nat.mul 3 d) (Nat.mul n (Nat.add n 1))

/-- The sum of `dev` over the pairs made of the row `r` and each row of the list. -/
def part (n : Nat) (r : List Nat) : List (List Nat) → Nat
  | [] => 0
  | q :: qs => Nat.add (dev n (dist r q)) (part n r qs)

/-- Three times the imbalance: the sum of `dev` over all pairs of rows of the table. -/
def imb (n : Nat) : List (List Nat) → Nat
  | [] => 0
  | r :: rs => Nat.add (part n r rs) (imb n rs)

/-- Some Latin square of order `n`, given by its table of positions, has imbalance exactly `4n(n - 1)/9`. -/
def Attains (n : Nat) : Prop :=
  ∃ t : List (List Nat), isLatin n t = true ∧ Nat.mul 3 (imb n t) = Nat.mul (Nat.mul 4 n) (Nat.sub n 1)

/-! ## Near-perfect permutations

One way to a square that reaches the bound, from the same paper (Definition 4 and Proposition 5). Take a list `s`
that holds each of `0 … n - 1` once, and turn it by one place, by two, and so on up to `n - 1` places. If the
distance between `s` and each of these turns is `a` or `a + 2`, where `a = (n(n + 1) - 2)/3`, then the table whose
rows are `s` and its turns, `spun n s`, is a Latin square that reaches the bound. -/

/-- The list turned by one place: its first entry goes to the end. -/
def turn : List Nat → List Nat
  | [] => []
  | x :: xs => List.append xs [x]

/-- The list and its turns: `k` rows, the list turned by 0, 1, …, `k - 1` places. -/
def spun : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | k + 1, s => s :: spun k (turn s)

/-- `f` is `a` or `a + 2`. -/
def hit (a f : Nat) : Bool := or (Nat.beq f a) (Nat.beq f (Nat.add a 2))

/-- Each of the next `k` turns of `t` is at distance `a` or `a + 2` from `s`. -/
def turns (a : Nat) (s : List Nat) : Nat → List Nat → Bool
  | 0, _ => true
  | k + 1, t => and (hit a (dist s (turn t))) (turns a s k (turn t))

/-- `s` is a near-perfect permutation of order `n`: `n` leaves 1 when divided by 3, `s` holds each of `0 … n - 1`
once, and each of its `n - 1` turns is at distance `a` or `a + 2` from it, where `a = (n(n + 1) - 2)/3`. -/
def nearPerfect (n : Nat) (s : List Nat) : Bool :=
  and (Nat.beq (Nat.mod n 3) 1)
    (and (perm n s) (turns (Nat.div (Nat.sub (Nat.mul n (Nat.add n 1)) 2) 3) s (Nat.sub n 1) s))

/-! ## Small examples, and things the check must refuse -/

example : gap 3 7 = 4 := by decide
example : gap 7 3 = 4 := by decide
example : dist [0, 1, 2, 3] [1, 3, 0, 2] = 6 := by decide
example : bits [1, 3, 0, 2] = 15 := by decide
example : perm 4 [1, 3, 0, 2] = true := by decide
-- an entry twice, an entry too large, an entry too few
example : perm 4 [1, 3, 1, 2] = false := by decide
example : perm 4 [1, 3, 4, 2] = false := by decide
example : perm 4 [1, 3, 0] = false := by decide
example : perm 3 [0, 1, 2, 0] = false := by decide
example : heads [[1, 2], [3, 4]] = [1, 3] := by decide
example : tails [[1, 2], [3, 4]] = [[2], [4]] := by decide
-- order 4: the rows are the turns of 0, 1, 3, 2
example : isLatin 4 [[0, 1, 3, 2], [1, 3, 2, 0], [3, 2, 0, 1], [2, 0, 1, 3]] = true := by decide
-- rows that are right and a column that is not
example : isLatin 4 [[0, 1, 3, 2], [0, 1, 3, 2], [3, 2, 0, 1], [2, 0, 1, 3]] = false := by decide
-- a row too few, and a row too many
example : isLatin 4 [[0, 1, 3, 2], [1, 3, 2, 0], [3, 2, 0, 1]] = false := by decide
example : isLatin 3 [[0, 1, 2], [1, 2, 0], [2, 0, 1], [0, 1, 2]] = false := by decide
-- the empty table is a Latin square of order 0 and of no other order
example : isLatin 0 [] = true := by decide
example : isLatin 1 [] = false := by decide
-- order 4: six pairs of rows, four at distance 6 and two at distance 8; 20/3 is the even spread
example : imb 4 [[0, 1, 3, 2], [1, 3, 2, 0], [3, 2, 0, 1], [2, 0, 1, 3]] = 16 := by decide
example : Nat.mul 3 16 = Nat.mul (Nat.mul 4 4) (Nat.sub 4 1) := by decide
-- a Latin square of order 4 that does not reach the bound: every pair of rows is at distance 4 or 8
example : isLatin 4 [[0, 1, 2, 3], [1, 0, 3, 2], [2, 3, 0, 1], [3, 2, 1, 0]] = true := by decide
example : imb 4 [[0, 1, 2, 3], [1, 0, 3, 2], [2, 3, 0, 1], [3, 2, 1, 0]] = 32 := by decide
example : turn [0, 1, 3, 2] = [1, 3, 2, 0] := by decide
example : spun 4 [0, 1, 3, 2] = [[0, 1, 3, 2], [1, 3, 2, 0], [3, 2, 0, 1], [2, 0, 1, 3]] := by decide
example : nearPerfect 4 [0, 1, 3, 2] = true := by decide
example : nearPerfect 4 [0, 2, 1, 3] = false := by decide
example : nearPerfect 7 [0, 1, 3, 4, 5, 2, 6] = true := by decide
example : nearPerfect 7 [0, 1, 2, 3, 4, 5, 6] = false := by decide
-- an order that does not leave 1 when divided by 3 has no near-perfect permutation in this sense
example : nearPerfect 3 [0, 1, 2] = false := by decide
example : nearPerfect 5 [0, 1, 2, 3, 4] = false := by decide

end Latin
