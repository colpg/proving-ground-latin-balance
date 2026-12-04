import Latin.Statements

/-! Written by tools/make_answer.py from a table of positions of order 25: its rows, the check that it is a Latin
square, the sum for each row against the rows after it, and the lemmas that add these up. -/

namespace Latin.Answer25

def r0 : List Nat := [10, 17, 12, 2, 5, 3, 16, 1, 18, 9, 15, 11, 23, 19, 4, 8, 7, 22, 24, 6, 20, 21, 0, 13, 14]
def r1 : List Nat := [17, 12, 2, 5, 3, 16, 1, 18, 9, 15, 11, 23, 19, 4, 8, 7, 22, 24, 6, 20, 21, 0, 13, 14, 10]
def r2 : List Nat := [12, 2, 5, 3, 16, 1, 18, 9, 15, 11, 23, 19, 4, 8, 7, 22, 24, 6, 20, 21, 0, 13, 14, 10, 17]
def r3 : List Nat := [2, 5, 3, 16, 1, 18, 9, 15, 11, 23, 19, 4, 8, 7, 22, 24, 6, 20, 21, 0, 13, 14, 10, 17, 12]
def r4 : List Nat := [5, 3, 16, 1, 18, 9, 15, 11, 23, 19, 4, 8, 7, 22, 24, 6, 20, 21, 0, 13, 14, 10, 17, 12, 2]
def r5 : List Nat := [3, 16, 1, 18, 9, 15, 11, 23, 19, 4, 8, 7, 22, 24, 6, 20, 21, 0, 13, 14, 10, 17, 12, 2, 5]
def r6 : List Nat := [16, 1, 18, 9, 15, 11, 23, 19, 4, 8, 7, 22, 24, 6, 20, 21, 0, 13, 14, 10, 17, 12, 2, 5, 3]
def r7 : List Nat := [1, 18, 9, 15, 11, 23, 19, 4, 8, 7, 22, 24, 6, 20, 21, 0, 13, 14, 10, 17, 12, 2, 5, 3, 16]
def r8 : List Nat := [18, 9, 15, 11, 23, 19, 4, 8, 7, 22, 24, 6, 20, 21, 0, 13, 14, 10, 17, 12, 2, 5, 3, 16, 1]
def r9 : List Nat := [9, 15, 11, 23, 19, 4, 8, 7, 22, 24, 6, 20, 21, 0, 13, 14, 10, 17, 12, 2, 5, 3, 16, 1, 18]
def r10 : List Nat := [15, 11, 23, 19, 4, 8, 7, 22, 24, 6, 20, 21, 0, 13, 14, 10, 17, 12, 2, 5, 3, 16, 1, 18, 9]
def r11 : List Nat := [11, 23, 19, 4, 8, 7, 22, 24, 6, 20, 21, 0, 13, 14, 10, 17, 12, 2, 5, 3, 16, 1, 18, 9, 15]
def r12 : List Nat := [23, 19, 4, 8, 7, 22, 24, 6, 20, 21, 0, 13, 14, 10, 17, 12, 2, 5, 3, 16, 1, 18, 9, 15, 11]
def r13 : List Nat := [19, 4, 8, 7, 22, 24, 6, 20, 21, 0, 13, 14, 10, 17, 12, 2, 5, 3, 16, 1, 18, 9, 15, 11, 23]
def r14 : List Nat := [4, 8, 7, 22, 24, 6, 20, 21, 0, 13, 14, 10, 17, 12, 2, 5, 3, 16, 1, 18, 9, 15, 11, 23, 19]
def r15 : List Nat := [8, 7, 22, 24, 6, 20, 21, 0, 13, 14, 10, 17, 12, 2, 5, 3, 16, 1, 18, 9, 15, 11, 23, 19, 4]
def r16 : List Nat := [7, 22, 24, 6, 20, 21, 0, 13, 14, 10, 17, 12, 2, 5, 3, 16, 1, 18, 9, 15, 11, 23, 19, 4, 8]
def r17 : List Nat := [22, 24, 6, 20, 21, 0, 13, 14, 10, 17, 12, 2, 5, 3, 16, 1, 18, 9, 15, 11, 23, 19, 4, 8, 7]
def r18 : List Nat := [24, 6, 20, 21, 0, 13, 14, 10, 17, 12, 2, 5, 3, 16, 1, 18, 9, 15, 11, 23, 19, 4, 8, 7, 22]
def r19 : List Nat := [6, 20, 21, 0, 13, 14, 10, 17, 12, 2, 5, 3, 16, 1, 18, 9, 15, 11, 23, 19, 4, 8, 7, 22, 24]
def r20 : List Nat := [20, 21, 0, 13, 14, 10, 17, 12, 2, 5, 3, 16, 1, 18, 9, 15, 11, 23, 19, 4, 8, 7, 22, 24, 6]
def r21 : List Nat := [21, 0, 13, 14, 10, 17, 12, 2, 5, 3, 16, 1, 18, 9, 15, 11, 23, 19, 4, 8, 7, 22, 24, 6, 20]
def r22 : List Nat := [0, 13, 14, 10, 17, 12, 2, 5, 3, 16, 1, 18, 9, 15, 11, 23, 19, 4, 8, 7, 22, 24, 6, 20, 21]
def r23 : List Nat := [13, 14, 10, 17, 12, 2, 5, 3, 16, 1, 18, 9, 15, 11, 23, 19, 4, 8, 7, 22, 24, 6, 20, 21, 0]
def r24 : List Nat := [14, 10, 17, 12, 2, 5, 3, 16, 1, 18, 9, 15, 11, 23, 19, 4, 8, 7, 22, 24, 6, 20, 21, 0, 13]

theorem latin : Latin.isLatin 25 [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = true := by decide +kernel

theorem p0 : Latin.part 25 r0 [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 64 := by decide +kernel
theorem p1 : Latin.part 25 r1 [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 62 := by decide +kernel
theorem p2 : Latin.part 25 r2 [r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 60 := by decide +kernel
theorem p3 : Latin.part 25 r3 [r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 56 := by decide +kernel
theorem p4 : Latin.part 25 r4 [r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 54 := by decide +kernel
theorem p5 : Latin.part 25 r5 [r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 52 := by decide +kernel
theorem p6 : Latin.part 25 r6 [r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 48 := by decide +kernel
theorem p7 : Latin.part 25 r7 [r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 46 := by decide +kernel
theorem p8 : Latin.part 25 r8 [r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 42 := by decide +kernel
theorem p9 : Latin.part 25 r9 [r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 40 := by decide +kernel
theorem p10 : Latin.part 25 r10 [r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 38 := by decide +kernel
theorem p11 : Latin.part 25 r11 [r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 36 := by decide +kernel
theorem p12 : Latin.part 25 r12 [r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 32 := by decide +kernel
theorem p13 : Latin.part 25 r13 [r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 28 := by decide +kernel
theorem p14 : Latin.part 25 r14 [r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 26 := by decide +kernel
theorem p15 : Latin.part 25 r15 [r16, r17, r18, r19, r20, r21, r22, r23, r24] = 24 := by decide +kernel
theorem p16 : Latin.part 25 r16 [r17, r18, r19, r20, r21, r22, r23, r24] = 22 := by decide +kernel
theorem p17 : Latin.part 25 r17 [r18, r19, r20, r21, r22, r23, r24] = 18 := by decide +kernel
theorem p18 : Latin.part 25 r18 [r19, r20, r21, r22, r23, r24] = 16 := by decide +kernel
theorem p19 : Latin.part 25 r19 [r20, r21, r22, r23, r24] = 12 := by decide +kernel
theorem p20 : Latin.part 25 r20 [r21, r22, r23, r24] = 10 := by decide +kernel
theorem p21 : Latin.part 25 r21 [r22, r23, r24] = 8 := by decide +kernel
theorem p22 : Latin.part 25 r22 [r23, r24] = 4 := by decide +kernel
theorem p23 : Latin.part 25 r23 [r24] = 2 := by decide +kernel
theorem p24 : Latin.part 25 r24 [] = 0 := by decide +kernel

theorem e25 : Latin.imb 25 [] = 0 := Latin.imb_nil 25
theorem e24 : Latin.imb 25 [r24] = 0 := Latin.imb_cons p24 e25
theorem e23 : Latin.imb 25 [r23, r24] = 2 := Latin.imb_cons p23 e24
theorem e22 : Latin.imb 25 [r22, r23, r24] = 6 := Latin.imb_cons p22 e23
theorem e21 : Latin.imb 25 [r21, r22, r23, r24] = 14 := Latin.imb_cons p21 e22
theorem e20 : Latin.imb 25 [r20, r21, r22, r23, r24] = 24 := Latin.imb_cons p20 e21
theorem e19 : Latin.imb 25 [r19, r20, r21, r22, r23, r24] = 36 := Latin.imb_cons p19 e20
theorem e18 : Latin.imb 25 [r18, r19, r20, r21, r22, r23, r24] = 52 := Latin.imb_cons p18 e19
theorem e17 : Latin.imb 25 [r17, r18, r19, r20, r21, r22, r23, r24] = 70 := Latin.imb_cons p17 e18
theorem e16 : Latin.imb 25 [r16, r17, r18, r19, r20, r21, r22, r23, r24] = 92 := Latin.imb_cons p16 e17
theorem e15 : Latin.imb 25 [r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 116 := Latin.imb_cons p15 e16
theorem e14 : Latin.imb 25 [r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 142 := Latin.imb_cons p14 e15
theorem e13 : Latin.imb 25 [r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 170 := Latin.imb_cons p13 e14
theorem e12 : Latin.imb 25 [r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 202 := Latin.imb_cons p12 e13
theorem e11 : Latin.imb 25 [r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 238 := Latin.imb_cons p11 e12
theorem e10 : Latin.imb 25 [r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 276 := Latin.imb_cons p10 e11
theorem e9 : Latin.imb 25 [r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 316 := Latin.imb_cons p9 e10
theorem e8 : Latin.imb 25 [r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 358 := Latin.imb_cons p8 e9
theorem e7 : Latin.imb 25 [r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 404 := Latin.imb_cons p7 e8
theorem e6 : Latin.imb 25 [r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 452 := Latin.imb_cons p6 e7
theorem e5 : Latin.imb 25 [r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 504 := Latin.imb_cons p5 e6
theorem e4 : Latin.imb 25 [r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 558 := Latin.imb_cons p4 e5
theorem e3 : Latin.imb 25 [r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 614 := Latin.imb_cons p3 e4
theorem e2 : Latin.imb 25 [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 674 := Latin.imb_cons p2 e3
theorem e1 : Latin.imb 25 [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 736 := Latin.imb_cons p1 e2
theorem e0 : Latin.imb 25 [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24] = 800 := Latin.imb_cons p0 e1

end Latin.Answer25

theorem Latin.order_25 : Latin.order_25.Statement :=
  Latin.attains_intro [Latin.Answer25.r0, Latin.Answer25.r1, Latin.Answer25.r2, Latin.Answer25.r3, Latin.Answer25.r4, Latin.Answer25.r5, Latin.Answer25.r6, Latin.Answer25.r7, Latin.Answer25.r8, Latin.Answer25.r9, Latin.Answer25.r10, Latin.Answer25.r11, Latin.Answer25.r12, Latin.Answer25.r13, Latin.Answer25.r14, Latin.Answer25.r15, Latin.Answer25.r16, Latin.Answer25.r17, Latin.Answer25.r18, Latin.Answer25.r19, Latin.Answer25.r20, Latin.Answer25.r21, Latin.Answer25.r22, Latin.Answer25.r23, Latin.Answer25.r24] Latin.Answer25.latin Latin.Answer25.e0 (by decide)
