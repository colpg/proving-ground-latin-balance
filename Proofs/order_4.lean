import Latin.Statements

/-! Written by tools/make_answer.py from a table of positions of order 4: its rows, the check that it is a Latin
square, the sum for each row against the rows after it, and the lemmas that add these up. -/

namespace Latin.Answer4

def r0 : List Nat := [2, 3, 0, 1]
def r1 : List Nat := [3, 0, 1, 2]
def r2 : List Nat := [0, 1, 2, 3]
def r3 : List Nat := [1, 2, 3, 0]

theorem latin : Latin.isLatin 4 [r0, r1, r2, r3] = true := by decide +kernel

theorem p0 : Latin.part 4 r0 [r1, r2, r3] = 8 := by decide +kernel
theorem p1 : Latin.part 4 r1 [r2, r3] = 6 := by decide +kernel
theorem p2 : Latin.part 4 r2 [r3] = 2 := by decide +kernel
theorem p3 : Latin.part 4 r3 [] = 0 := by decide +kernel

theorem e4 : Latin.imb 4 [] = 0 := Latin.imb_nil 4
theorem e3 : Latin.imb 4 [r3] = 0 := Latin.imb_cons p3 e4
theorem e2 : Latin.imb 4 [r2, r3] = 2 := Latin.imb_cons p2 e3
theorem e1 : Latin.imb 4 [r1, r2, r3] = 8 := Latin.imb_cons p1 e2
theorem e0 : Latin.imb 4 [r0, r1, r2, r3] = 16 := Latin.imb_cons p0 e1

end Latin.Answer4

theorem Latin.order_4 : Latin.order_4.Statement :=
  Latin.attains_intro [Latin.Answer4.r0, Latin.Answer4.r1, Latin.Answer4.r2, Latin.Answer4.r3] Latin.Answer4.latin Latin.Answer4.e0 (by decide)
