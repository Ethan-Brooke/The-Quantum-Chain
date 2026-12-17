/-
APF Foundation Ledger — definition node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 756; research, record 196)
name: APFOne_ACoinOnAWaysTwoPartsWithQuarterTurnEntriesItsPowersAFrameOfItAndTheRoundWalkItsThreeTicksMakeWithTheMovesAndTheirMoments
title: A coin on a way's two parts with quarter-turn entries, its powers, a frame of it, and the round walk its three
 ticks make, with the moves and their moments
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 15:18 Pacific: "Derive the two final items".
status: DEFINITIONS; research rows under record 196.
statement: (1) GI: a Gaussian integer, with sum, product and conjugate. (2) qturn: the quarter turns. (3) M2: a
 two-by-two matrix of Gaussian integers, with product, sum, scaling, one and powers. (4) coin: a coin with
 quarter-turn entries. (5) DoublesWeight: orthogonal columns. (6) RoundBringsFrameBack: the cube a multiple of one.
 (7) frame: a turn of each part and a common turn, at every tick. (8) relayM and mirrorM. (9) partM: the part on a
 side. (10) moveM: a coin's round move along a body diagonal. (11) gsgn: a side's sign. (12) moment0 and momentX,
 momentY, momentZ: the moves summed, and weighed by their side along each axis.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/

import Definitions.Def_APFPaper6_MarksOnTheGrid
set_option autoImplicit false

namespace APFOne.Coins

/-- 1. A Gaussian integer. -/
structure GI where
  re : ℤ
  im : ℤ
  deriving DecidableEq

def gadd (a b : GI) : GI := ⟨a.re + b.re, a.im + b.im⟩
def gmul (a b : GI) : GI := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def gconj (a : GI) : GI := ⟨a.re, -a.im⟩
def gzero : GI := ⟨0, 0⟩

/-- 2. The quarter turns: i taken n times. -/
def qturn : Fin 4 → GI
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 0⟩
  | 3 => ⟨0, -1⟩

/-- 3. A two-by-two matrix of Gaussian integers, by rows: (a, b, c, d) is [[a, b], [c, d]]. -/
structure M2 where
  a : GI
  b : GI
  c : GI
  d : GI
  deriving DecidableEq

def mmul (M N : M2) : M2 :=
  ⟨gadd (gmul M.a N.a) (gmul M.b N.c), gadd (gmul M.a N.b) (gmul M.b N.d),
    gadd (gmul M.c N.a) (gmul M.d N.c), gadd (gmul M.c N.b) (gmul M.d N.d)⟩
def madd (M N : M2) : M2 := ⟨gadd M.a N.a, gadd M.b N.b, gadd M.c N.c, gadd M.d N.d⟩
def mneg (M : M2) : M2 := ⟨gmul ⟨-1, 0⟩ M.a, gmul ⟨-1, 0⟩ M.b, gmul ⟨-1, 0⟩ M.c, gmul ⟨-1, 0⟩ M.d⟩
def mscal (g : GI) (M : M2) : M2 := ⟨gmul g M.a, gmul g M.b, gmul g M.c, gmul g M.d⟩
def mone : M2 := ⟨⟨1, 0⟩, gzero, gzero, ⟨1, 0⟩⟩
def mpow (M : M2) : ℕ → M2
  | 0 => mone
  | n + 1 => mmul M (mpow M n)

/-- 4. A coin with quarter-turn entries, given by four counts of the turn. -/
def coin (e : Fin 4 × Fin 4 × Fin 4 × Fin 4) : M2 := ⟨qturn e.1, qturn e.2.1, qturn e.2.2.1, qturn e.2.2.2⟩

/-- 5. The coin splits evenly and doubles the weight: its two columns are orthogonal (each entry, a quarter turn,
has weight one). -/
def DoublesWeight (M : M2) : Prop := gadd (gmul (gconj M.a) M.b) (gmul (gconj M.c) M.d) = gzero

instance (M : M2) : Decidable (DoublesWeight M) := by unfold DoublesWeight; infer_instance

/-- 6. A round of three ticks brings the frame back: the coin's cube is a multiple of one. -/
def RoundBringsFrameBack (M : M2) : Prop := (mpow M 3).b = gzero ∧ (mpow M 3).c = gzero ∧ (mpow M 3).a = (mpow M 3).d

instance (M : M2) : Decidable (RoundBringsFrameBack M) := by unfold RoundBringsFrameBack; infer_instance

/-- 7. A frame of a coin: each part turned by its own count, the same at every tick, and a common turn of both
parts at every tick: i^n times D M D⁻¹, with D the turn of the first part by u and of the second by v. -/
def frame (u v n : Fin 4) (M : M2) : M2 :=
  ⟨gmul (qturn n) M.a, gmul (qturn n) (gmul (qturn u) (gmul (qturn (-v)) M.b)),
    gmul (qturn n) (gmul (qturn v) (gmul (qturn (-u)) M.c)), gmul (qturn n) M.d⟩

/-- 8. The grid's relay, (a, b) to (a + ib, a - ib), and its mirror, (a, b) to (a - ib, a + ib)'s conjugate form
[[1, -i], [1, i]]. -/
def relayM : M2 := ⟨⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, -1⟩⟩
def mirrorM : M2 := ⟨⟨1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩

/-- 9. The part on a side: the first part for a move with the axis, the second for a move against it. -/
def partM (s : Bool) : M2 := if s then ⟨⟨1, 0⟩, gzero, gzero, gzero⟩ else ⟨gzero, gzero, gzero, ⟨1, 0⟩⟩

/-- 10. The round walk a coin makes: its move along a body diagonal, on the second axis, the third and the first. -/
def moveM (M : M2) (sx sy sz : Bool) : M2 := mmul (partM sx) (mmul M (mmul (partM sz) (mmul M (mmul (partM sy) M))))

/-- 11. The sign of a side, as a Gaussian integer. -/
def gsgn (s : Bool) : GI := if s then ⟨1, 0⟩ else ⟨-1, 0⟩

/-- 12. The walk's moments: the moves summed, and summed weighed by their side along each axis. -/
def bsumM (f : Bool → M2) : M2 := madd (f true) (f false)
def moment0 (M : M2) : M2 := bsumM fun sx => bsumM fun sy => bsumM fun sz => moveM M sx sy sz
def momentX (M : M2) : M2 := bsumM fun sx => bsumM fun sy => bsumM fun sz => mscal (gsgn sx) (moveM M sx sy sz)
def momentY (M : M2) : M2 := bsumM fun sx => bsumM fun sy => bsumM fun sz => mscal (gsgn sy) (moveM M sx sy sz)
def momentZ (M : M2) : M2 := bsumM fun sx => bsumM fun sy => bsumM fun sz => mscal (gsgn sz) (moveM M sx sy sz)

end APFOne.Coins
