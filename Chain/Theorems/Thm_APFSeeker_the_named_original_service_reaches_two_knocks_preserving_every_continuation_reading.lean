/-
APF Foundation Ledger — theorem candidate, 2026-12-10
name: APFSeeker_the_named_original_service_reaches_two_knocks_preserving_every_continuation_reading
title: A selected history from the original named memory serves and then runs both knocks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Builder's staged certificate row 611, the two original ring updates and the wire retaining their feedbacks.
status: Executable history in the supplied original world.
statement: The original server fulfills its whole carried task and two appended physical knocks reverse its field and preserve its continuation readings at exactly three keys.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_ring_interiors_can_be_cleared_with_both_feedback_forms_kept
import Theorems.Thm_APFSeeker_two_coupled_knocks_preserve_all_mark_readings_exactly_for_two_fixed_rings
import Theorems.Thm_APFSeeker_a_suffix_after_a_reached_three_key_history_runs_from_its_finish_and_counts_the_spent_keys
import Theorems.Thm_APFSeeker_the_compact_097_certificate_held_two_member_families_on_the_canonical_domain_their_retained_finish_and_the_two_family_ends

set_option autoImplicit false

namespace Seeker.Ring109

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight APFMark.Inside
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open APFOne.TurnWriter (knock writer)
open APFPaper6 APFPaper6.TurnRule3
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Dispatch (keys)
open Seeker.Return (satisfies cls)
open Seeker.Price086 (bill86)
open LawsOfForm (value)

/-- The field of every raw room is multiplied by minus one by the two native knocks. -/
theorem actualNegative (x : APFOne.St gTwo) :
    (act knock (act knock x)).1.2 = CornerScalar.field (-1,0) x.1.2 := by
  change turnField (turnField x.1.2) = _
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp [turnField,turnJ,turnInPlace,uTurn,qmul,CornerScalar.field,CornerScalar.joint,
      CornerScalar.num,TwoWays.cmul]

/-- The original service preserves both entire off-list readings at the reached finish. -/
private theorem finishReadings (m : APFMark.Words.St twoModulators) :
    readsCell (firstOf (flatFinish m).2) = readsCell (firstOf m) ∧
    readsCell (secondOf (flatFinish m).2) = readsCell (secondOf m) := by
  have h : (flatFinish m).2.2 = m.2 := funext (Seeker.Service097.off97 m)
  simp only [readsCell,firstOf,secondOf,h,and_self]

/-- The home field on the served trial really changes under the pair of knocks. -/
theorem homeChanges (m : APFMark.Words.St twoModulators) :
    (act knock (act knock (flatFinish m))).1.2 site site ≠ (flatFinish m).1.2 site site := by
  have h : (flatFinish m).1.2 = TwoWaysGrid.onlyAtJ site site
      (CornerScalar.joint Seeker.Derivation.zeroGain TwoWays.singlet) := by
    change CornerScalar.field Seeker.Derivation.zeroGain (TwoWaysGrid.onlyAtJ site site TwoWays.singlet) = _
    rw [CornerScalar.localized]
  rw [actualNegative,h]
  simp only [CornerScalar.field,TwoWaysGrid.onlyAtJ,and_self,if_true]
  decide +kernel

/-- A pair of zero interiors suffices for the actual negative field to keep all original
continuations. The two feedback bits may be arbitrary. -/
private theorem profileOnZero (C : NNReal) (x : APFOne.St gTwo) (b c : Bool)
    (left : readsCell (firstOf x.2) = (b,fun _ => false))
    (right : readsCell (secondOf x.2) = (c,fun _ => false)) :
    let y := act knock (act knock x)
    y.1.2 = CornerScalar.field (-1,0) x.1.2 ∧
    (∀ i, value (y.2.1 i) = value (x.2.1 i)) ∧
    (∀ j, value (y.2.2 j) = value (x.2.2 j)) ∧
    InClass C gTwo y = InClass C gTwo x := by
  intro y
  have zeros (q : Bool) : (q, fun _ => false) ∈
      ([(false, fun _ => false), (false, fun _ => true), (true, fun _ => false),
        (true, fun j : Fin 8 => decide (j.val % 4 ≠ 0))] : List APFPaper5.K1.SideAndRing.St) := by
    cases q <;> simp
  have v := (pairedFixed109 (0,0) x).2 ⟨by rw [left]; exact zeros _,by rw [right]; exact zeros _⟩
  have g := actualNegative x
  have axy : ReturnTest.agrees y (CornerScalar.state (-1,0) x) := ⟨Prod.ext rfl g,v⟩
  exact ⟨g,v.1,v.2,(ReturnTest.agree_gives_same_profile C _ _ axy).trans
      (CornerScalar.profile C (-1,0) (by decide) x)⟩

/-- At the cut immediately after the native preparation, even at the literal occupant,
two knocks reverse the whole field and preserve all mark values and every continuation. -/
theorem profileOnPrepared (C : NNReal) (s : APFOne.St gTwo) :
    let x : APFOne.St gTwo := (s.1,runWire twoModulators.dims retainFeedbackWire s.2)
    let y := act knock (act knock x)
    y.1.2 = CornerScalar.field (-1,0) x.1.2 ∧
    (∀ i, value (y.2.1 i) = value (x.2.1 i)) ∧
    (∀ j, value (y.2.2 j) = value (x.2.2 j)) ∧
    InClass C gTwo y = InClass C gTwo x := by
  intro x
  have h := (retainedReadings s.2).2.2.2
  exact profileOnZero C x _ _ h.1 h.2

/-- At the reached service finish, both knocks restore all mark readings and all original
continuation readings under the same budget. The entire field has the opposite sign. -/
theorem chosenProfile (C : NNReal) (m : APFMark.Words.St twoModulators) :
    let z := runWire twoModulators.dims retainFeedbackWire m
    let x := flatFinish z
    let y := act knock (act knock x)
    y.1.2 = CornerScalar.field (-1,0) x.1.2 ∧
    (∀ i, value (y.2.1 i) = value (x.2.1 i)) ∧
    (∀ j, value (y.2.2 j) = value (x.2.2 j)) ∧
    InClass C gTwo y = InClass C gTwo x := by
  intro z x
  have a := (retainedReadings m).2.2.2
  have f := finishReadings z
  exact profileOnZero C x _ _ (f.1.trans a.1) (f.2.trans a.2)

/-- One history runs the native preparation, the original serving protocol, and two native
knocks. Both finishes meet the full family. The continuation class and the three charges are exact. -/
theorem namedOccurrence (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let m := (occTwo site).2
    let z := runWire twoModulators.dims retainFeedbackWire m
    let s := start site b m
    let v : Word Fr gTwo gTwo := retainFeedback.append sameWord.val.2
    let x := flatFinish z
    let k := Word.cons knock (Word.single knock)
    let y := act knock (act knock x)
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo (start site b z) sameWord.val ∧
    step gTwo gTwo (writer site) (flatCut b z) (flatWrite z) ∧
    Executes step (pKeepTwo site).val.2 (flatWrite z) x ∧
    Executes step v s x ∧ InClass C gTwo s ⟨gTwo,v⟩ ∧ satisfies C hr x ∧
    Executes step k x y ∧ Executes step (v.append k) s y ∧
    InClass C gTwo s ⟨gTwo,v.append k⟩ ∧ satisfies C hr y ∧
    y.1.2 = CornerScalar.field (-1,0) x.1.2 ∧
    InClass C gTwo y = InClass C gTwo x ∧
    y.1.2 site site ≠ x.1.2 site site ∧
    charge (v.append k) = keys ∧ (∀ ε, bill86 ε (v.append k) = 3 * ε) ∧
    ∀ {h : APFOne.Ctx} (u : Word Fr gTwo h), InClass C gTwo s ⟨h,(v.append k).append u⟩ ↔
      (∃ t, Executes step u y t) ∧ APFOne.calibration gTwo (keys ∪ charge u) ≤ cap C gTwo := by
  intro m z s v x k y
  have zero : charge retainFeedback = ∅ := retainedKeys
  obtain ⟨occ,member,a,wr,kp,serv,ok,task,cost,_⟩ :=
    Seeker.Service097.serves97 C hc hr b m z retainFeedback (retainedRun s)
      (zero ▸ Finset.empty_subset _)
  have pair := (twoKnocks109 (0,0) x).1
  have run : Executes step (v.append k) s y :=
    (executes_append step _ _ _ _).2 ⟨x,serv,pair⟩
  have one : keptFrag gTwo gTwo gTwo knock ⊆ keys := by
    intro r h
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
    rw [Seeker.Dispatch.keys,ServingMotion.original_records]
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have ksub : charge k ⊆ keys := by
    change keptFrag gTwo gTwo gTwo knock ∪ (keptFrag gTwo gTwo gTwo knock ∪ ∅) ⊆ keys
    simpa using one
  have sum : charge (v.append k) = keys := by
    exact (charge_append v k).trans ((congrArg (fun t => t ∪ charge k)
      (show charge v = keys from cost)).trans (Finset.union_eq_left.mpr ksub))
  have prof := chosenProfile C m
  have equal : cls C y = cls C x := Quot.sound prof.2.2.2
  have finalTask : satisfies C hr y := by
    intro t ht
    rw [equal]
    exact task t ht
  have budget : APFOne.calibration gTwo (charge v) ≤ cap C gTwo := ok.2
  have whole : InClass C gTwo s ⟨gTwo,v.append k⟩ := by
    refine ⟨⟨_,run⟩,?_⟩
    change APFOne.calibration gTwo (charge (v.append k)) ≤ cap C gTwo
    rwa [sum,← (show charge v = keys from cost)]
  exact ⟨occ,member,a,wr,kp,serv,ok,task,pair,run,whole,finalTask,prof.1,prof.2.2.2,
    homeChanges z,sum,Seeker.Service097.priced97 _ sum,fun {_} u => suffixAfterThreeKeys C _ run sum u⟩

end Seeker.Ring109
