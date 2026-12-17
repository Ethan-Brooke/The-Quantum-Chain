/-
APF Foundation Ledger — definition node (Sib, 2026-12-16; research, record 196)
name: APFTwoG_TheGridsOwnWordsAtAPairOfPlacesOnTheTwoGaussianNumber
title: The grid's own words at a pair of places: runs of one way that end in the context they began in, read on the
 joint field; the ring they generate; and moves at one place, and at one pair of places, restated on two whole
 Gaussian numbers per heading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 17:25 Pacific: "proceed", to Sib's question "Shall I restate the K4 and K5 ends
 on two Gaussian numbers per heading now, and answer Auditor 194A?" (the builder's tee-up of 17:17, advice (1)).
 RESTATED from
 Def_APFOne_TheGridsOwnWordsAtAPairOfPlacesRunsOfAWayThatEndInTheContextTheyBeganTheRingTheyGenerateAndMovesAtAPair by
 the table of Def_APFTwoG_AWaysNumberAsTwoWholeGaussianNumbersOneForEachHeadingTheirSumAndWholeMultiples: Num4 ->
 NumG, nadd -> gadd, nscale -> gscale, and the namespaces that touch the number moved under APFTwoG. Changed beyond
 the table: nothing. checks/RESTATEMENT_DIFF.txt shows every line.
status: SUPPLIED definitions; nothing here is an input or a claim.
statement: in words. 1. single p0 h v: a field held at one first place p0 alone, on the first way's heading h (true:
 its first heading), with v q there for each second place q. 2. move k h p: one step along axis k, ahead on the first
 heading and behind on the second. 3. coef t h: what the turn does to a part on heading h that lands on heading t:
 one, i, one, minus i. 4. walk1 a L, walk2 a L: a run of one way from axis a: at each step a tick of that way along
 the present axis, then a making by that way at a place on a side; the axis moves on by one each tick, as the grid's
 contexts do. roundList and round1: a round of the first way from p0, a making there and six steps along the three
 axes in turn and back, so that it comes back to p0. 5. Words1, Words2: one way's words read on the field: a making at
 a place, then a run whose ticks number a multiple of three, so that the word ends in the context it began in. 6.
 exch: the two ways exchanged on a field. 7. fadd, fneg, GenF S: sums and reverses of fields, and the ring the field
 maps S generate. 8. at1 p0 f, at2 q0 f, atPair p0 q0 f: the move f of the joint done at first place p0 (every second
 place), at second place q0 (every first place), or at the pair (p0, q0) alone; nought elsewhere.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFTwoG_TheK4TargetAtAPairOfPlacesOnTheTwoGaussianNumber
import Definitions.Def_APFTwoG_TwoWaysOnTheGridOnTheTwoGaussianNumber

set_option autoImplicit false

namespace APFTwoG.GridK4

open APFPaper6.TurnRule3 APFTwoG.TwoWays APFTwoG.TwoWaysGrid APFTwoG.MarkGrid APFTwoG.TheK4Target

/-- 1. A field held at one first place alone, on one heading of the first way. -/
def single (p0 : V3) (h : Bool) (v : V3 → NumG) : JField := fun p q =>
  if p = p0 then (if h then (v q, zero4) else (zero4, v q)) else zeroJ

/-- 2. One step along an axis: ahead on the first heading, behind on the second. -/
def move (k : Fin 3) (h : Bool) (p : V3) : V3 := if h then ahead k p else behind k p

/-- 3. What the turn does to a part on heading `h` that lands on heading `t`. -/
def coef : Bool → Bool → NumG → NumG
  | true, true, b => b
  | true, false, b => quarter b
  | false, true, b => b
  | false, false, b => gscale (-1) (quarter b)

/-- 3. The part of a joint on the first way's heading `h`. -/
def part (h : Bool) (J : Joint2) : NumG := if h then J.1 else J.2

/-- 4. A run of the first way from axis `a`: a tick, then a making, the axis moving on each tick. -/
def walk1 : Fin 3 → List (V3 × Bool) → JField → JField
  | _, [], Ψ => Ψ
  | a, (p, s) :: rest, Ψ => walk1 (a + 1) rest (madeFirstF p s (tickFirst a Ψ))

/-- 4. A run of the second way from axis `a`. -/
def walk2 : Fin 3 → List (V3 × Bool) → JField → JField
  | _, [], Ψ => Ψ
  | a, (q, s) :: rest, Ψ => walk2 (a + 1) rest (madeSecondF q s (tickSecond a Ψ))

/-- 4. The six places and sides of a round from `p0`: along the three axes in turn, then along each again the
other way, so the round comes back to `p0`. -/
def roundList (a : Fin 3) (p0 : V3) (s1 s2 s3 : Bool) : List (V3 × Bool) :=
  let p1 := move a s1 p0
  let p2 := move (a + 1) s2 p1
  let p3 := move (a + 1 + 1) s3 p2
  let p4 := move (a + 1 + 1 + 1) (!s1) p3
  let p5 := move (a + 1 + 1 + 1 + 1) (!s2) p4
  [(p1, s1), (p2, s2), (p3, s3), (p4, !s1), (p5, !s2), (move (a + 1 + 1 + 1 + 1 + 1) (!s3) p5, !s3)]

/-- 4. A round of the first way: a making at `p0` on side `s0`, then the six steps of `roundList`. -/
def round1 (a : Fin 3) (p0 : V3) (s0 s1 s2 s3 : Bool) : JField → JField :=
  fun Ψ => walk1 a (roundList a p0 s1 s2 s3) (madeFirstF p0 s0 Ψ)

/-- 5. The first way's words read on the field, ending in the context they began in. -/
def Words1 : (JField → JField) → Prop := fun F =>
  ∃ (p : V3) (s : Bool) (a : Fin 3) (L : List (V3 × Bool)), L.length % 3 = 0 ∧
    F = fun Ψ => walk1 a L (madeFirstF p s Ψ)

/-- 5. The second way's words read on the field. -/
def Words2 : (JField → JField) → Prop := fun F =>
  ∃ (q : V3) (s : Bool) (a : Fin 3) (L : List (V3 × Bool)), L.length % 3 = 0 ∧
    F = fun Ψ => walk2 a L (madeSecondF q s Ψ)

/-- 6. The two ways exchanged on a field. -/
def exch (Ψ : JField) : JField := fun p q => swapJ (Ψ q p)

/-- 7. The sum of two fields. -/
def fadd (Ψ Φ : JField) : JField := fun p q => jadd (Ψ p q) (Φ p q)

/-- 7. A field with every part reversed. -/
def fneg (Ψ : JField) : JField := fun p q => jneg (Ψ p q)

/-- 7. The ring a set of field maps generates. -/
inductive GenF (S : (JField → JField) → Prop) : (JField → JField) → Prop
  | mem {F : JField → JField} : S F → GenF S F
  | one : GenF S id
  | comp {F G : JField → JField} : GenF S F → GenF S G → GenF S (F ∘ G)
  | add {F G : JField → JField} : GenF S F → GenF S G → GenF S (fun Ψ => fadd (F Ψ) (G Ψ))
  | neg {F : JField → JField} : GenF S F → GenF S (fun Ψ => fneg (F Ψ))

/-- 8. A move of the joint done at one first place, at every second place; nought elsewhere. -/
def at1 (p0 : V3) (f : Joint2 → Joint2) : JField → JField := fun Ψ p q =>
  if p = p0 then f (Ψ p q) else zeroJ

/-- 8. A move of the joint done at one second place, at every first place; nought elsewhere. -/
def at2 (q0 : V3) (f : Joint2 → Joint2) : JField → JField := fun Ψ p q =>
  if q = q0 then f (Ψ p q) else zeroJ

/-- 8. A move of the joint done at one pair of places alone; nought elsewhere. -/
def atPair (p0 q0 : V3) (f : Joint2 → Joint2) : JField → JField := fun Ψ p q =>
  if p = p0 ∧ q = q0 then f (Ψ p q) else zeroJ

end APFTwoG.GridK4
