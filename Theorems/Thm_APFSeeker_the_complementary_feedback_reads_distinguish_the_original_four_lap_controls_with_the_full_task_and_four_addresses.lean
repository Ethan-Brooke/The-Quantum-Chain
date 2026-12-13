/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 135
name: APFSeeker_the_complementary_feedback_reads_distinguish_the_original_four_lap_controls_with_the_full_task_and_four_addresses
title: The original four-lap histories are separated by reference-calibrated native positive reads
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 135. Paper 1 Supplement v9.28, original four-lap control 134 and the native mark wire and read.
statement: At effective capacity four each matching route and read serves the original task for four keys; the mismatched guard cannot run. Later words still require execution and the entire spent union to fit.
-/
import Theorems.Thm_APFSeeker_the_original_flight_keeps_both_own_cells_drawn_and_its_two_control_endpoints_have_opposite_feedback_readings

set_option autoImplicit false
open APFPaper1.Continuation APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (Room keys)
open Seeker.Match128 (finished written prepared key)
open Seeker.Return (satisfies)
open APFMark.Inside LawsOfForm

namespace Seeker.MarkControl135
noncomputable section

/-- The feedback bit used in the comparison is the one in the original named memory. -/
theorem namedReference : reference = value (named83.2 0) := by
  exact congrArg value (a_cell_off_the_list_drawn_is_that_cell twoModulators.dims
    (written false named83).2 (0 : Fin 18))

theorem matchedSetting (hit guess : Bool) :
    value ((cut hit).2.2 0) = wanted guess ↔ hit = guess := by
  rw [feedback]
  cases hit <;> cases guess <;> cases h : reference <;> simp [wanted,h]

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hit guess : Bool) :
    let x := FirstPairRecord.start site false named83
    let v := probe (wanted guess)
    let w := (route hit).append v
    let y := cut hit
    let z := finish y (wanted guess)
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    Derivation.sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step Derivation.sameWord.val.2 (prepared false named83) (finished false named83) ∧
    InClass C gTwo (prepared false named83) Derivation.sameWord.val ∧
    Executes step (route hit) x y ∧ satisfies C hr y ∧
    (∀ i : Fin 2, value (y.2.1 i) = true) ∧
    (Executes step v y z ↔ hit = guess) ∧
    (InClass C gTwo x ⟨gTwo,w⟩ ↔ hit = guess ∧ 4 ≤ cap C gTwo) ∧
    charge Derivation.sameWord.val.2 = keys ∧ charge w = insert key keys ∧
    (∀ ε, Price086.bill86 ε w = 4 * ε) ∧
    (hit = guess → Executes step w x z ∧ satisfies C hr z ∧
      ∀ {j : APFOne.Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,w.append u⟩ ↔
        (∃ v', Executes step u z v') ∧ calibration gTwo (insert key keys ∪ charge u) ≤ cap C gTwo) := by
  intro x v w y z
  obtain ⟨own,member,serve,ad,_,_,_,_,pre,met,three,paid,_,_,future⟩ :=
    PhaseTest134.named C hc hr false (if hit then 1 else 0)
  have price : charge (route hit) = insert key keys := paid
  have sub : charge v ⊆ insert key keys := (cost _).trans (Finset.subset_insert _ _)
  have total : charge w = insert key keys := (charge_append _ _).trans
    ((congrArg (· ∪ charge v) price).trans (Finset.union_eq_left.mpr sub))
  have size : calibration gTwo (insert key keys) = 4 := by rw [← Run128.chargeAll]; exact Run128.sizeAll
  have runV : Executes step v y z ↔ hit = guess :=
    (runs _ _ _).trans ((and_iff_right rfl).trans (matchedSetting _ _))
  have same : (∃ v', Executes step v y v') ↔ hit = guess := by
    constructor
    · rintro ⟨v',hv⟩
      exact (matchedSetting _ _).mp ((runs _ _ _).mp hv).2
    · exact fun h => ⟨_,runV.mpr h⟩
  have budget : (calibration gTwo (insert key keys ∪ charge v) ≤ cap C gTwo) ↔
      4 ≤ cap C gTwo := by rw [Finset.union_eq_left.mpr sub,size]
  refine ⟨own,member,serve,ad,pre,met,ownDrawn _,runV,(future v).trans (and_congr same budget),
    three,total,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge w) = 4 * ε
    rw [total,size,mul_comm]
  · intro matched
    have full : Executes step w x z :=
      (executes_append step _ _ _ _).mpr ⟨_,pre,runV.mpr matched⟩
    refine ⟨full,taskAfter C hr hit _ ((matchedSetting _ _).mpr matched) met,?_⟩
    intro j u
    rw [Close124.fitsAfter C w full,total]

end
end Seeker.MarkControl135
