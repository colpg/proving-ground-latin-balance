import Latin.Statements

/-! Written by tools/make_answer.py from a table of positions of order 13: its rows, the check that it is a Latin
square, the sum for each row against the rows after it, and the lemmas that add these up. -/

namespace Latin.Answer13

def r0 : List Nat := [2, 5, 9, 8, 1, 6, 0, 4, 10, 3, 11, 12, 7]
def r1 : List Nat := [5, 9, 8, 1, 6, 0, 4, 10, 3, 11, 12, 7, 2]
def r2 : List Nat := [9, 8, 1, 6, 0, 4, 10, 3, 11, 12, 7, 2, 5]
def r3 : List Nat := [8, 1, 6, 0, 4, 10, 3, 11, 12, 7, 2, 5, 9]
def r4 : List Nat := [1, 6, 0, 4, 10, 3, 11, 12, 7, 2, 5, 9, 8]
def r5 : List Nat := [6, 0, 4, 10, 3, 11, 12, 7, 2, 5, 9, 8, 1]
def r6 : List Nat := [0, 4, 10, 3, 11, 12, 7, 2, 5, 9, 8, 1, 6]
def r7 : List Nat := [4, 10, 3, 11, 12, 7, 2, 5, 9, 8, 1, 6, 0]
def r8 : List Nat := [10, 3, 11, 12, 7, 2, 5, 9, 8, 1, 6, 0, 4]
def r9 : List Nat := [3, 11, 12, 7, 2, 5, 9, 8, 1, 6, 0, 4, 10]
def r10 : List Nat := [11, 12, 7, 2, 5, 9, 8, 1, 6, 0, 4, 10, 3]
def r11 : List Nat := [12, 7, 2, 5, 9, 8, 1, 6, 0, 4, 10, 3, 11]
def r12 : List Nat := [7, 2, 5, 9, 8, 1, 6, 0, 4, 10, 3, 11, 12]

theorem latin : Latin.isLatin 13 [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12] = true := by decide +kernel

theorem p0 : Latin.part 13 r0 [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12] = 32 := by decide +kernel
theorem p1 : Latin.part 13 r1 [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12] = 28 := by decide +kernel
theorem p2 : Latin.part 13 r2 [r3, r4, r5, r6, r7, r8, r9, r10, r11, r12] = 26 := by decide +kernel
theorem p3 : Latin.part 13 r3 [r4, r5, r6, r7, r8, r9, r10, r11, r12] = 22 := by decide +kernel
theorem p4 : Latin.part 13 r4 [r5, r6, r7, r8, r9, r10, r11, r12] = 20 := by decide +kernel
theorem p5 : Latin.part 13 r5 [r6, r7, r8, r9, r10, r11, r12] = 18 := by decide +kernel
theorem p6 : Latin.part 13 r6 [r7, r8, r9, r10, r11, r12] = 16 := by decide +kernel
theorem p7 : Latin.part 13 r7 [r8, r9, r10, r11, r12] = 14 := by decide +kernel
theorem p8 : Latin.part 13 r8 [r9, r10, r11, r12] = 12 := by decide +kernel
theorem p9 : Latin.part 13 r9 [r10, r11, r12] = 10 := by decide +kernel
theorem p10 : Latin.part 13 r10 [r11, r12] = 6 := by decide +kernel
theorem p11 : Latin.part 13 r11 [r12] = 4 := by decide +kernel
theorem p12 : Latin.part 13 r12 [] = 0 := by decide +kernel

theorem e13 : Latin.imb 13 [] = 0 := Latin.imb_nil 13
theorem e12 : Latin.imb 13 [r12] = 0 := Latin.imb_cons p12 e13
theorem e11 : Latin.imb 13 [r11, r12] = 4 := Latin.imb_cons p11 e12
theorem e10 : Latin.imb 13 [r10, r11, r12] = 10 := Latin.imb_cons p10 e11
theorem e9 : Latin.imb 13 [r9, r10, r11, r12] = 20 := Latin.imb_cons p9 e10
theorem e8 : Latin.imb 13 [r8, r9, r10, r11, r12] = 32 := Latin.imb_cons p8 e9
theorem e7 : Latin.imb 13 [r7, r8, r9, r10, r11, r12] = 46 := Latin.imb_cons p7 e8
theorem e6 : Latin.imb 13 [r6, r7, r8, r9, r10, r11, r12] = 62 := Latin.imb_cons p6 e7
theorem e5 : Latin.imb 13 [r5, r6, r7, r8, r9, r10, r11, r12] = 80 := Latin.imb_cons p5 e6
theorem e4 : Latin.imb 13 [r4, r5, r6, r7, r8, r9, r10, r11, r12] = 100 := Latin.imb_cons p4 e5
theorem e3 : Latin.imb 13 [r3, r4, r5, r6, r7, r8, r9, r10, r11, r12] = 122 := Latin.imb_cons p3 e4
theorem e2 : Latin.imb 13 [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12] = 148 := Latin.imb_cons p2 e3
theorem e1 : Latin.imb 13 [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12] = 176 := Latin.imb_cons p1 e2
theorem e0 : Latin.imb 13 [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12] = 208 := Latin.imb_cons p0 e1

end Latin.Answer13

theorem Latin.order_13 : Latin.order_13.Statement :=
  Latin.attains_intro [Latin.Answer13.r0, Latin.Answer13.r1, Latin.Answer13.r2, Latin.Answer13.r3, Latin.Answer13.r4, Latin.Answer13.r5, Latin.Answer13.r6, Latin.Answer13.r7, Latin.Answer13.r8, Latin.Answer13.r9, Latin.Answer13.r10, Latin.Answer13.r11, Latin.Answer13.r12] Latin.Answer13.latin Latin.Answer13.e0 (by decide)
