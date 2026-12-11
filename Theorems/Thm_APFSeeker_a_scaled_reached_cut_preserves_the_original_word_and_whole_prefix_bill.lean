/-
APF Foundation Ledger — reconstruction for Sib 325 item 3.
name: APFSeeker_a_scaled_reached_cut_preserves_the_original_word_and_whole_prefix_bill
title: Every scaled execution of a reached cut keeps its exact original word and future bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 101 original flight and tick cuts, 102 sharp profile depth, 105 launch commutator.
status: The supplied original serving world and its actual outward flights.
statement: A supplied prefix reaches the scaled cut on the same run. An executed cycle that spends only original keys compares every full-prefix suffix at that cut.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoOrderComparisonAtAnInteriorGridCut
import Theorems.Thm_APFSeeker_the_original_flight_reaches_its_sharp_support_and_its_profile_determines_depth_at_every_clock

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.CornerScalar (state)
open Seeker.Dispatch (Room keys)
open Seeker.Lineage092 Seeker.Orbit101 Seeker.Bill101 Seeker.TickOrbit101
open Seeker.Return (satisfies cls)
open Seeker.Derivation (sameWord)

open APFPaper6.TurnRule3

namespace APFOne.FieldContinuation
open APFPaper6.TwoWaysGrid
private theorem made_scaled (n : ℤ × ℤ) (w s : Bool) (p : V3) (F : JField) :
    madeF w p s (CornerScalar.field n F) = CornerScalar.field n (madeF w p s F) := by
  funext a b
  cases w <;> cases s <;> by_cases h : a=p <;> by_cases e : b=p <;>
    simp [madeF,madeFirstF,madeSecondF,h,e,CornerScalar.field,CornerScalar.joint,CornerScalar.num,
      TwoWays.cmul,TwoWays.gainFirst,TwoWays.gainSecond,MarkWorld.partOn,zeroJ]

private theorem act_scaled {g h : Ctx} (n : ℤ × ℤ) (f : Fr g h) (x : St g) :
    act f (CornerScalar.state n x) = CornerScalar.state n (act f x) := by
  cases f with
  | marks a f => rfl
  | knockBoth g => exact Prod.ext (Prod.ext rfl (CornerScalar.turn n _)) rfl
  | grid b f =>
    cases f with
    | rd | rdPair => rfl
    | tick1 => exact Prod.ext (Prod.ext rfl (CornerScalar.tick n _ _).1) rfl
    | tick2 => exact Prod.ext (Prod.ext rfl (CornerScalar.tick n _ _).2) rfl
    | mk w p s => exact Prod.ext (Prod.ext rfl (made_scaled n w s p _)) rfl
    | mkPair p s =>
      refine Prod.ext (Prod.ext rfl ?_) rfl
      change onlyAtJ p p (gainPair s (CornerScalar.joint n _)) = _
      rw [CornerScalar.project,CornerScalar.localized]
      rfl

theorem terminal_scaled {g h : Ctx} (n : ℤ × ℤ) (w : Word Fr g h) (x : St g) :
    terminal w (CornerScalar.state n x) = CornerScalar.state n (terminal w x) := by
  induction w with
  | nil => rfl
  | cons f rest ih =>
    change terminal rest (act f _) = CornerScalar.state n (terminal rest (act f x))
    rw [act_scaled,ih]


end APFOne.FieldContinuation

namespace Seeker.Pair083
open APFOne.FieldContinuation (terminal terminal_scaled)
theorem scale83 {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h}
    (s : ℤ × ℤ) (nz : s ≠ (0,0)) (e : Executes step w x y) :
    Executes step w (state s x) (state s y) := by
  obtain ⟨z,k⟩ := (CornerScalar.word s nz w x).mpr ⟨y,e⟩
  have a := reached83 w k
  rw [terminal_scaled,reached83 w e] at a
  exact a.symm ▸ k

end Seeker.Pair083

namespace Seeker.Commute105
private theorem finishRuns {a b : Ctx} {x : Room} {y : St a} {p : Word Fr gTwo a}
    (go : Executes step p x y) (v : Word Fr a b) :
    (∃ z, Executes step (p.append v) x z) ↔ ∃ z, Executes step v y z := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨y',h1,h2⟩ := (executes_append step _ _ _ _).mp h
    have e := (Seeker.Pair083.reached83 _ h1).symm.trans (Seeker.Pair083.reached83 _ go)
    exact ⟨z,e ▸ h2⟩
  · rintro ⟨z,h⟩; exact ⟨z,(executes_append step _ _ _ _).mpr ⟨y,go,h⟩⟩

/-- Reuse the actual prefix that reached a scaled cut. The initial room here is
the literal original room of that prefix. No new scaled preparation is needed. -/
theorem appendAtScaled (C : NNReal) (hc : 1 ≤ C) (x : Room) (o : Offset)
    (m : St (clock o)) (a g : ℤ × ℤ) (ha : a ≠ (0,0)) (hg : g ≠ (0,0))
    (p : Word Fr gTwo (clock o)) (w : Word Fr (clock o) (clock o))
    (arrived : Executes step p x (state a m)) (paid : charge p = keys)
    (cycle : Executes step w m (state g m)) (small : charge w ⊆ keys) :
    Trip C x o (p.append w) p (state a (state g m)) (state a m) := by
  have go := (executes_append step _ _ _ _).mpr ⟨_,arrived,Seeker.Pair083.scale83 w a ha cycle⟩
  have cost : charge (p.append w) = keys := by
    rw [charge_append,paid,Finset.union_eq_left.mpr small]
  refine ⟨go,⟨⟨_,go⟩,?_⟩,?_,cost,?_,?_⟩
  · change calibration gTwo (charge _) ≤ cap C gTwo
    rw [cost]; exact (ServingMotion.admitted_from_start C hc TicksBeforePair.site Finset.univ).2
  · exact (CornerScalar.profile C a ha _).trans
      ((CornerScalar.profile C g hg _).trans (CornerScalar.profile C a ha m).symm)
  · intro ε; rw [cost,ServingMotion.exact_bill TicksBeforePair.site,mul_comm]
  · intro h v
    change (_ ∧ calibration gTwo (charge ((p.append w).append v)) ≤ _) ↔
      (_ ∧ calibration gTwo (charge (p.append v)) ≤ _)
    rw [charge_append (p.append w),charge_append p v,cost,paid]
    apply and_congr_left; intro _
    exact (finishRuns go v).trans ((CornerScalar.word a ha _ _).trans
      ((CornerScalar.word g hg _ _).trans ((CornerScalar.word a ha _ _).symm.trans (finishRuns arrived v).symm)))

end Seeker.Commute105
