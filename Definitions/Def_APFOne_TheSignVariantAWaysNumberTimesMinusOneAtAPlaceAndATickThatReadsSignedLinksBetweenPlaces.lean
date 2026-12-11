/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_TheSignVariantAWaysNumberTimesMinusOneAtAPlaceAndATickThatReadsSignedLinksBetweenPlaces
title: Call 33 (c), the test: the sign variant of the grid half. A way's number at a place times minus one; links between places for each way, per axis; the tick of each way reading the links it crosses as signs; and the sign variant's step and what can follow
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 07:13 Pacific: "Yes test c - this is going to iron itself out I feel, let's
 continue". Call 33 of the note of pass 234, option (c), typed first as a test. Def_APFPaper6_TheTieAsAWord
 (the tied grid). Def_APFPaper6_MarksOnTheGrid (the places behind and ahead, the field rule).
 Def_APFPaper6_TwoWaysOnTheGrid (each way's tick).
status: SUPPLIED definitions. The sign variant has the tied grid's records, fragments, bills and capacity.
 It differs only in its state, which adds links between places for each way, and in its ticks, which read
 those links. At even links its ticks are the grid's.
statement: in words.
 1. negN, negJ: a number, and a joint, times minus one.
 2. sg b: times minus one when b holds.
 3. sgnAt p: a field of numbers with the number at p times minus one.
 4. assemble: the field rule at a place, from what comes from behind and what comes from ahead.
 5. tickFieldS k l: the field rule on axis k, reading the link crossed from behind and the link crossed to
    ahead as signs.
 6. tickFirstS, tickSecondS: each way's tick through its links.
 7. signField w p: way w's number at p times minus one.
 8. flip1, flipAround p: the links into and out of p flipped, on one axis and on every axis.
 9. SS: the sign variant's state, a grid state with each way's links. flipLinks w p: way w's links at p
    flipped.
 10. gaugeS w p: way w's number at p times minus one, with that way's links into and out of p flipped.
 11. runsS, actS, stepS, InClassS: the sign variant's execution and what can follow.
 12. evenS: a grid state with every link even.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheVariantsStepAndWhatCanFollowInIt

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFOne.Signed

open APFPaper6.TiedGrid

/-- 1. A number, and a joint, times minus one. -/
def negN (q : Num4) : Num4 := ⟨-q.r, -q.x, -q.y, -q.z⟩

def negJ (J : APFPaper6.TwoWays.Joint2) : APFPaper6.TwoWays.Joint2 := (negN J.1, negN J.2)

/-- 2. Times minus one when `b` holds. -/
def sg (b : Bool) (q : Num4) : Num4 := if b then negN q else q

/-- 3. A field of numbers with the number at `p` times minus one. -/
def sgnAt (p : V3) (ψ : V3 → Num4) : V3 → Num4 := fun a => if a = p then negN (ψ a) else ψ a

/-- 4. The field rule at a place, from what comes from behind and what comes from ahead. -/
def assemble (X Y : Num4) : Num4 :=
  ⟨(APFPaper6.MarkWorld.relay X).r, (APFPaper6.MarkWorld.relay X).x, (APFPaper6.MarkWorld.relay Y).y,
    (APFPaper6.MarkWorld.relay Y).z⟩

/-- 5. The field rule on axis `k`, reading the link crossed from behind and the link crossed to ahead as
signs. The link at `q` is the one between `q` and the place ahead of it. -/
def tickFieldS (k : Fin 3) (l : V3 → Bool) (ψ : V3 → Num4) : V3 → Num4 := fun a =>
  assemble (sg (l (APFPaper6.MarkGrid.behind k a)) (ψ (APFPaper6.MarkGrid.behind k a)))
    (sg (l a) (ψ (APFPaper6.MarkGrid.ahead k a)))

/-- Links between places, one for each axis and place. -/
abbrev Links : Type := Fin 3 → V3 → Bool

/-- 6. The first way's tick through its links. -/
def tickFirstS (k : Fin 3) (L : Links) (Ψ : APFPaper6.TwoWaysGrid.JField) : APFPaper6.TwoWaysGrid.JField :=
  fun a q => APFPaper6.TwoWaysGrid.swapJ
    (tickFieldS k (L k) (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Ψ p' q)).1) a,
      tickFieldS k (L k) (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Ψ p' q)).2) a)

/-- The second way's tick through its links. -/
def tickSecondS (k : Fin 3) (L : Links) (Ψ : APFPaper6.TwoWaysGrid.JField) : APFPaper6.TwoWaysGrid.JField :=
  fun p q => (tickFieldS k (L k) (fun q' => (Ψ p q').1) q, tickFieldS k (L k) (fun q' => (Ψ p q').2) q)

/-- 7. Way `w`'s number at `p` times minus one. -/
def signField : Bool → V3 → APFPaper6.TwoWaysGrid.JField → APFPaper6.TwoWaysGrid.JField
  | true, p, Ψ => fun a b => if a = p then negJ (Ψ a b) else Ψ a b
  | false, p, Ψ => fun a b => if b = p then negJ (Ψ a b) else Ψ a b

/-- 8. The links into and out of `p` flipped, on one axis and on every axis. -/
def flip1 (k : Fin 3) (p : V3) (l : V3 → Bool) : V3 → Bool := fun q =>
  if q = p ∨ q = APFPaper6.MarkGrid.behind k p then !l q else l q

def flipAround (p : V3) (L : Links) : Links := fun k => flip1 k p (L k)

/-- 9. The sign variant's state: a grid state with the first way's links and the second way's. -/
abbrev SS : Type := St × (Links × Links)

def flipLinks : Bool → V3 → Links × Links → Links × Links
  | true, p, L => (flipAround p L.1, L.2)
  | false, p, L => (L.1, flipAround p L.2)

/-- 10. Way `w`'s number at `p` times minus one, with that way's links into and out of `p` flipped. -/
def gaugeS (w : Bool) (p : V3) (x : SS) : SS := ((x.1.1, signField w p x.1.2), flipLinks w p x.2)

/-- 11. The sign variant's execution: the grid's, with each tick through its way's links. -/
def runsS {g h : Ctx} (f : Fr g h) (x : SS) : Prop := runs f x.1

def actS : {g h : Ctx} → Fr g h → SS → SS
  | _, _, .tick1 c, x => ((x.1.1, tickFirstS (c.1 + 1) x.2.1 x.1.2), x.2)
  | _, _, .tick2 c, x => ((x.1.1, tickSecondS (c.2 + 1) x.2.2 x.1.2), x.2)
  | _, _, f, x => (act f x.1, x.2)

abbrev RawS : Ctx → Type := fun _ => SS

def stepS : (g h : Ctx) → Fr g h → RawS g → RawS h → Prop := fun _ _ f x y => runsS f x ∧ y = actS f x

abbrev InClassS (C : NNReal) : (g : Ctx) → RawS g → APFPaper1.Continuation.WordFrom Fr g → Prop :=
  APFPaper1.Continuation.Cont stepS resource calibration (cap C)

/-- 12. A grid state with every link even. -/
def evenS (x : St) : SS := (x, (fun _ _ => false, fun _ _ => false))

end APFOne.Signed
