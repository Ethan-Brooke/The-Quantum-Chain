/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFBridge_OneWayAtAPlaceAsPaper5sFragmentMixturesOfNumbersHeldThereAndWordsReadAtEveryPlaceAndSide
title: The bridge at one place: one way through any links, at a place p, made into Paper 5's fragment. Its states are finite mixtures with rational weights of numbers held at p; its measurements are lists of steps with no making, read at every place they can reach and on both sides; its effects are finite sets of a measurement's outcomes; its weight is the world's record weight, scaled down by two for each tick and by the number's own weight
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 15:21 Pacific: "keep motion supplied - we will derive eventually. continue
 with bridge." Amendment F, item 2. Sib's row 110 and MSG_165 (15:05): effects of rank one alone and pure states alone
 fail the closure reading, so effects are finite sets of outcomes and states are rational mixtures. Row 104's target.
 The tick through links (Sib) and the one way's words through links (passes 245 and after).
status: SUPPLIED definitions on the far end's bridge. Nothing is derived from the inputs. The states' mixing and the
 effects' coarse graining are choices of the bridge, not words or states of the world.
statement: in words.
 1. cpart s q: the part of a way's number on side s as a complex number: with the axis r + i x, against it y + i z.
 2. vec q: the two parts as a vector.
 3. lin2 a b X Y: two whole multiples of two numbers, added.
 4. NoMake l: a list of steps with no making.
 5. ticks l: the number of ticks in a list.
 6. reach S l: the places a list can leave anything at, from a set of places.
 7. e1 and e2: the number with the part with the axis one, and the number with the part against it one.
 8. row L l p q s: the row a list reads at q on side s, from e1 and from e2 held at p alone.
 9. outer a: a row times its adjoint. ket u: a vector times its adjoint.
 10. Meas, Out p m and Eff p: the measurements, a measurement's outcomes (a place it reaches from p, and a side),
     and the effects (a measurement and a finite set of its outcomes).
 11. Mix: finite mixtures, with rational weights summing to one, of numbers of weight not nought.
 12. reading L l p q s v: the world's record weight a list leaves at q on side s, from v held at p alone.
 13. worldWeight L p s x: each number's record weights over the effect's outcomes, summed, scaled down by two for
     each tick and by the number's own weight, and mixed.
 14. bridge L p: the fragment. rhoOf s and effOf L p x: the matrices the bridge gives a mixture and an effect.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. Nothing here says a weight is a
 probability.
-/
import Definitions.Def_APFOne_OneWaysWordsThroughLinksAndTheWordsAtAPlaceWithOneLinkOfCountOneForOneWayAndTheJoint
import Definitions.Def_APFTarget_TheFarEndPaper5sSoundFragmentAndItsFourSaturationConditionsAsNamedFurtherKs

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFBridge

/-- 1. A way's part on side `s` as a complex number. -/
def cpart : Bool → Num4 → ℂ
  | true, q => ⟨q.r, q.x⟩
  | false, q => ⟨q.y, q.z⟩

/-- 2. A way's number as a vector of two complex numbers. -/
def vec (q : Num4) : Fin 2 → ℂ := ![cpart true q, cpart false q]

/-- 3. Two whole multiples of two numbers, added. -/
def lin2 (a b : ℤ) (X Y : Num4) : Num4 :=
  ⟨a * X.r + b * Y.r, a * X.x + b * Y.x, a * X.y + b * Y.y, a * X.z + b * Y.z⟩

/-- 4. A list of steps with no making. -/
def NoMake (l : List APFOne.Mirror.OneStep) : Prop :=
  ∀ st ∈ l, ∀ (q : V3) (s : Bool), st ≠ APFOne.Mirror.OneStep.make q s

/-- 5. The number of ticks in a list. -/
def ticks : List APFOne.Mirror.OneStep → ℕ
  | [] => 0
  | .tick _ :: l => ticks l + 1
  | .make _ _ :: l => ticks l
  | .knock :: l => ticks l

/-- 6. The places a list can leave anything at, from a finite set of places. -/
def reach : Finset V3 → List APFOne.Mirror.OneStep → Finset V3
  | S, [] => S
  | S, .tick k :: l =>
      reach (S.image (APFPaper6.MarkGrid.ahead k) ∪ S.image (APFPaper6.MarkGrid.behind k)) l
  | _, .make q _ :: l => reach {q} l
  | S, .knock :: l => reach S l

/-- 7. The part with the axis one. -/
def e1 : Num4 := ⟨1, 0, 0, 0⟩

/-- 7. The part against the axis one. -/
def e2 : Num4 := ⟨0, 0, 1, 0⟩

/-- 8. The row a list reads at `q` on side `s`, from `e1` and from `e2` held at `p` alone. -/
def row (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (p q : V3) (s : Bool) : Fin 2 → ℂ :=
  ![cpart s (APFOne.Mirror.runThrough L l (APFPaper6.MarkGrid.onlyAt p e1) q),
    cpart s (APFOne.Mirror.runThrough L l (APFPaper6.MarkGrid.onlyAt p e2) q)]

/-- 9. A row times its adjoint. -/
def outer (a : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := fun i j => star (a i) * a j

/-- 9. A vector times its adjoint. -/
def ket (u : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := fun i j => u i * star (u j)

/-- 10. The measurements: lists of steps with no making. -/
abbrev Meas : Type := {l : List APFOne.Mirror.OneStep // NoMake l}

/-- 10. A measurement's outcomes: a place it can reach from `p`, and a side. -/
abbrev Out (p : V3) (m : Meas) : Type := {q : V3 // q ∈ reach {p} m.1} × Bool

/-- 10. The effects: a measurement and a finite set of its outcomes. -/
abbrev Eff (p : V3) : Type := Σ m : Meas, Finset (Out p m)

/-- 11. Finite mixtures, with rational weights summing to one, of numbers of weight not nought. -/
abbrev Mix : Type :=
  Σ k : ℕ, {c : Fin k → ℚ × Num4 // (∀ i, 0 ≤ (c i).1 ∧ weight (c i).2 ≠ 0) ∧ ∑ i, (c i).1 = 1}

/-- 12. The world's record weight a list leaves at `q` on side `s`, from `v` held at `p` alone. -/
def reading (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (p q : V3) (s : Bool) (v : Num4) : ℤ :=
  weight (APFPaper6.MarkWorld.partOn s (APFOne.Mirror.runThrough L l (APFPaper6.MarkGrid.onlyAt p v) q))

/-- 13. The world's weight of an effect on a mixture. -/
noncomputable def worldWeight (L : APFOne.Quarter.LinksQ) (p : V3) (s : Mix) (x : Eff p) : ℝ :=
  ∑ i, ((s.2.1 i).1 : ℝ) * ((∑ o ∈ x.2, (reading L x.1.1 p o.1.1 o.2 (s.2.1 i).2 : ℝ)) /
    ((2 : ℝ) ^ ticks x.1.1 * (weight (s.2.1 i).2 : ℝ)))

/-- 14. The bridge's fragment at `p`. -/
noncomputable def bridge (L : APFOne.Quarter.LinksQ) (p : V3) : APFTarget.Fragment where
  St := Mix
  Ef := Eff p
  Ms := Meas
  Out := Out p
  outFin := fun _ => inferInstance
  effectOf := fun m o => ⟨m, {o}⟩
  weight := worldWeight L p

/-- 14. The density matrix the bridge gives a mixture. -/
noncomputable def rhoOf (s : Mix) : Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
  ∑ k, ((((s.2.1 k).1 : ℝ) / (weight (s.2.1 k).2 : ℝ) : ℝ) : ℂ) * ket (vec (s.2.1 k).2) i j

/-- 14. The matrix the bridge gives an effect. -/
noncomputable def effOf (L : APFOne.Quarter.LinksQ) (p : V3) (x : Eff p) : Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
  (((1 : ℝ) / (2 : ℝ) ^ ticks x.1.1 : ℝ) : ℂ) * ∑ o ∈ x.2, outer (row L x.1.1 p o.1.1 o.2) i j

end APFBridge
