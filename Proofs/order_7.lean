import Latin.Statements

/-! Written by tools/make_answer.py from a table of positions of order 7: its rows, the check that it is a Latin
square, the sum for each row against the rows after it, and the lemmas that add these up. -/

namespace Latin.Answer7

def r0 : List Nat := [0, 1, 3, 4, 5, 2, 6]
def r1 : List Nat := [1, 3, 4, 5, 2, 6, 0]
def r2 : List Nat := [3, 4, 5, 2, 6, 0, 1]
def r3 : List Nat := [4, 5, 2, 6, 0, 1, 3]
def r4 : List Nat := [5, 2, 6, 0, 1, 3, 4]
def r5 : List Nat := [2, 6, 0, 1, 3, 4, 5]
def r6 : List Nat := [6, 0, 1, 3, 4, 5, 2]

theorem latin : Latin.isLatin 7 [r0, r1, r2, r3, r4, r5, r6] = true := by decide +kernel

theorem p0 : Latin.part 7 r0 [r1, r2, r3, r4, r5, r6] = 16 := by decide +kernel
theorem p1 : Latin.part 7 r1 [r2, r3, r4, r5, r6] = 14 := by decide +kernel
theorem p2 : Latin.part 7 r2 [r3, r4, r5, r6] = 12 := by decide +kernel
theorem p3 : Latin.part 7 r3 [r4, r5, r6] = 8 := by decide +kernel
theorem p4 : Latin.part 7 r4 [r5, r6] = 4 := by decide +kernel
theorem p5 : Latin.part 7 r5 [r6] = 2 := by decide +kernel
theorem p6 : Latin.part 7 r6 [] = 0 := by decide +kernel

theorem e7 : Latin.imb 7 [] = 0 := Latin.imb_nil 7
theorem e6 : Latin.imb 7 [r6] = 0 := Latin.imb_cons p6 e7
theorem e5 : Latin.imb 7 [r5, r6] = 2 := Latin.imb_cons p5 e6
theorem e4 : Latin.imb 7 [r4, r5, r6] = 6 := Latin.imb_cons p4 e5
theorem e3 : Latin.imb 7 [r3, r4, r5, r6] = 14 := Latin.imb_cons p3 e4
theorem e2 : Latin.imb 7 [r2, r3, r4, r5, r6] = 26 := Latin.imb_cons p2 e3
theorem e1 : Latin.imb 7 [r1, r2, r3, r4, r5, r6] = 40 := Latin.imb_cons p1 e2
theorem e0 : Latin.imb 7 [r0, r1, r2, r3, r4, r5, r6] = 56 := Latin.imb_cons p0 e1

end Latin.Answer7

theorem Latin.order_7 : Latin.order_7.Statement :=
  Latin.attains_intro [Latin.Answer7.r0, Latin.Answer7.r1, Latin.Answer7.r2, Latin.Answer7.r3, Latin.Answer7.r4, Latin.Answer7.r5, Latin.Answer7.r6] Latin.Answer7.latin Latin.Answer7.e0 (by decide)
