/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_TheBridgeAtNoughtLinksOnTheOneWorldItsStepsTheTickTheCommonKnockAndTheOccupantsKnockAtAPointItsMeasurementsEffectsMixturesReadingsAndMatrices
title: The bridge at one place, retyped at nought links straight on the one world's grid: its steps are the grid's
 tick along an axis, the common knock, and the occupant's knock at one point; with its measurements, outcomes,
 effects, mixtures, the world's readings, the weight of an effect on a mixture, and the two matrices
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 07:56 Pacific: "Let's do 1-3", to this seat's plan in reply
 to his question of 07:52: (1) a names pass on the words read at one place, (2) the bridge retyped at nought links with the knock,
 (3) the scaling from the weight law. A direction; not a ruling. The bridge of record is
 Def_APFBridge_OneWayAtAPlaceAsPaper5sFragmentMixturesOfNumbersHeldThereAndWordsReadAtEveryPlaceAndSide (28 November,
 Amendment F, item 2). Its definitions 1 to 13 are carried here word for word with three changes, each named:
 (a) the links are nought, so a tick is the grid's own tick tickField (Sib, 27 November:
     at_even_links_the_tick_through_links_is_the_grids_tick);
 (b) a measurement is a list of steps with no making, so the step with a making is left out of the step type, and
     NoMake is not needed;
 (c) the occupant's knock at one point is added as a step (record 122; row 478, statement 2: it turns the number
     there by the unit and leaves every other point).
 The bridge's packaging as the far end's Fragment (its definition 14, first part) is left out: it needs the target's
 names, which are not under the ends.
status: SUPPLIED definitions. What each is, by this seat's first reading (BASIS 29): the step type, run, ticks, reach,
 e1, e2, cpart, vec, row, outer, ket and reading are names of the one world's own steps and readings; Mix, Out and Eff
 are the bridge's choices; worldWeight's scaling is shown forced, by the weight law, in the theorem file of row 487.
statement: definitions only, and no claim.
 1. Step: the grid's tick along an axis, the common knock, and the occupant's knock at a point.
 2. knockAt q ψ: the number at q turned by the unit; every other place as it was. Places compared coordinate by
    coordinate, as in row 478.
 3. run l ψ: the steps of l done in turn, the first first.
 4. ticks l: the number of ticks in l.
 5. reach S l: the places l can leave anything at, from a finite set of places.
 6. e1 and e2: the number with the part with the axis one, and the number with the part against it one.
 7. cpart s q and vec q: a way's part on side s as a complex number, and the two parts as a vector.
 8. row l p q s: the row l reads at q on side s, from e1 and from e2 held at p alone.
 9. outer a and ket u: a row times its adjoint, and a vector times its adjoint.
 10. Meas, Out p m and Eff p: the measurements, a measurement's outcomes, and the effects.
 11. Mix: finite mixtures, with rational weights summing to one, of numbers of weight not nought.
 12. reading l p q s v: the world's record weight l leaves at q on side s, from v held at p alone.
 13. worldWeight p x st: the weight of the effect x on the mixture st.
 14. rhoOf st and effOf p x: the matrices the bridge gives a mixture and an effect.
note: Beside the chain, not under it. No lane. Nothing here says a weight is a probability. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_MarksOnTheGrid
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFOne.BridgeAtNought

/-- 1. The steps: the grid's tick along an axis, the common knock, and the occupant's knock at a point. -/
inductive Step
  | tick (k : Fin 3)
  | knock
  | knockAt (q : V3)

/-- 2. The occupant's knock at the point `q`: the number there turned by the unit, every other place as it was. -/
def knockAt (q : V3) (ψ : V3 → Num4) : V3 → Num4 := fun p =>
  if p.x = q.x ∧ p.y = q.y ∧ p.z = q.z then iTurn (ψ p) else ψ p

/-- 3. The steps of a list done in turn, the first first. -/
def run : List Step → (V3 → Num4) → V3 → Num4
  | [], ψ => ψ
  | .tick k :: l, ψ => run l (tickField k ψ)
  | .knock :: l, ψ => run l (fun p => iTurn (ψ p))
  | .knockAt q :: l, ψ => run l (knockAt q ψ)

/-- 4. The number of ticks in a list. -/
def ticks : List Step → ℕ
  | [] => 0
  | .tick _ :: l => ticks l + 1
  | .knock :: l => ticks l
  | .knockAt _ :: l => ticks l

/-- 5. The places a list can leave anything at, from a finite set of places. -/
def reach : Finset V3 → List Step → Finset V3
  | S, [] => S
  | S, .tick k :: l => reach (S.image (ahead k) ∪ S.image (behind k)) l
  | S, .knock :: l => reach S l
  | S, .knockAt _ :: l => reach S l

/-- 6. The part with the axis one. -/
def e1 : Num4 := ⟨1, 0, 0, 0⟩

/-- 6. The part against the axis one. -/
def e2 : Num4 := ⟨0, 0, 1, 0⟩

/-- 7. A way's part on side `s` as a complex number. -/
def cpart : Bool → Num4 → ℂ
  | true, q => ⟨q.r, q.x⟩
  | false, q => ⟨q.y, q.z⟩

/-- 7. A way's number as a vector of two complex numbers. -/
def vec (q : Num4) : Fin 2 → ℂ := ![cpart true q, cpart false q]

/-- 8. The row a list reads at `q` on side `s`, from `e1` and from `e2` held at `p` alone. -/
def row (l : List Step) (p q : V3) (s : Bool) : Fin 2 → ℂ :=
  ![cpart s (run l (onlyAt p e1) q), cpart s (run l (onlyAt p e2) q)]

/-- 9. A row times its adjoint. -/
def outer (a : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := fun i j => star (a i) * a j

/-- 9. A vector times its adjoint. -/
def ket (u : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := fun i j => u i * star (u j)

/-- 10. The measurements: lists of steps. None has a making. -/
abbrev Meas : Type := List Step

/-- 10. A measurement's outcomes: a place it can reach from `p`, and a side. -/
abbrev Out (p : V3) (m : Meas) : Type := {q : V3 // q ∈ reach {p} m} × Bool

/-- 10. The effects: a measurement and a finite set of its outcomes. -/
abbrev Eff (p : V3) : Type := Σ m : Meas, Finset (Out p m)

/-- 11. Finite mixtures, with rational weights summing to one, of numbers of weight not nought. -/
abbrev Mix : Type :=
  Σ k : ℕ, {c : Fin k → ℚ × Num4 // (∀ i, 0 ≤ (c i).1 ∧ weight (c i).2 ≠ 0) ∧ ∑ i, (c i).1 = 1}

/-- 12. The world's record weight a list leaves at `q` on side `s`, from `v` held at `p` alone. -/
def reading (l : List Step) (p q : V3) (s : Bool) (v : Num4) : ℤ :=
  weight (APFPaper6.MarkWorld.partOn s (run l (onlyAt p v) q))

/-- 13. The weight of an effect on a mixture. -/
noncomputable def worldWeight (p : V3) (st : Mix) (x : Eff p) : ℝ :=
  ∑ i, ((st.2.1 i).1 : ℝ) * ((∑ o ∈ x.2, (reading x.1 p o.1.1 o.2 (st.2.1 i).2 : ℝ)) /
    ((2 : ℝ) ^ ticks x.1 * (weight (st.2.1 i).2 : ℝ)))

/-- 14. The density matrix the bridge gives a mixture. -/
noncomputable def rhoOf (st : Mix) : Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
  ∑ k, ((((st.2.1 k).1 : ℝ) / (weight (st.2.1 k).2 : ℝ) : ℝ) : ℂ) * ket (vec (st.2.1 k).2) i j

/-- 14. The matrix the bridge gives an effect. -/
noncomputable def effOf (p : V3) (x : Eff p) : Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
  (((1 : ℝ) / (2 : ℝ) ^ ticks x.1 : ℝ) : ℂ) * ∑ o ∈ x.2, outer (row x.1 p o.1.1 o.2) i j

end APFOne.BridgeAtNought
