/-
APF Foundation Ledger — theorem candidate, 2026-12-10
name: APFSeeker_the_original_serving_word_runs_on_the_twice_knocked_designated_occupant
title: The designated occupant serves from its own grid after two knocks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Trial 091, the original tied grid and pass 521 row 611 for the writer and keeper.
status: Theorem in the supplied original context.
statement: A selected wire and two physical knocks leave a nonzero return at the subsequent
 writer. The same original word executes with its entire carried family and three addresses.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_named_original_service_reaches_two_knocks_preserving_every_continuation_reading
import Theorems.Thm_APFSeeker_a_suffix_after_a_reached_three_key_history_runs_from_its_finish_and_counts_the_spent_keys
import Definitions.Def_APFSeeker_SharedWordsFromLocalInlet

set_option autoImplicit false

namespace Seeker.Ring109

open APFPaper1.Continuation APFPaper6 APFOne APFOne.OccupiedFlight APFMark.Inside
open APFOne.TicksBeforePair (site)
open APFOne.TurnWriter (knock writer pairKey writeServe)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair zeroJ)
open Seeker.Derivation (sameWord)
open Seeker.Dispatch (keys)
open Seeker.Price086 (bill86)
open Seeker.Return (satisfies)

/-- The exact signed home reading after the two original turns and the six native grid ticks. -/
theorem designatedHome :
    gainPair false (fly (fly (turnField (turnField (TiedGrid.occ site).2))) site site) =
      CornerScalar.joint (0,4) TwoWays.singlet := by
  decide +kernel

/-- A signed tied field suffices for the original server for each mark memory and book.
The ticks start on the presented grid, and the keeper ends on the reached writer output. -/
theorem serviceAtSignedGrid (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (y : APFOne.St gTwo)
    (fieldEq : y.1.2 = turnField (turnField (TiedGrid.occ site).2)) :
    let c : APFOne.St gTwo := ((y.1.1,fly (fly y.1.2)),y.2)
    let w := act (writer site) c
    let e := ServingMotion.finish w
    Executes step Seeker.Coupling.motion y c ∧
    gainPair false (c.1.2 site site) = CornerScalar.joint (0,4) TwoWays.singlet ∧
    step gTwo gTwo (writer site) c w ∧ Executes step (pKeepTwo site).val.2 w e ∧
    Executes step sameWord.val.2 y e ∧ InClass C gTwo y sameWord.val ∧ satisfies C hr e := by
  intro c w e
  have move : Executes step Seeker.Coupling.motion y c :=
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
     _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  have arrival : gainPair false (c.1.2 site site) = CornerScalar.joint (0,4) TwoWays.singlet := by
    change gainPair false (fly (fly y.1.2) site site) = _
    rw [fieldEq]
    exact designatedHome
  have nonzero : gainPair false (c.1.2 site site) ≠ zeroJ := by
    rw [arrival]
    decide
  have srv := (FullLinkedService.service_iff C hc hr c).2 nonzero
  have write : step gTwo gTwo (writer site) c w := srv.2.1
  have paid : w.1.1 (pairKey site) = true := by
    change Function.update c.1.1 (pairKey site) true (pairKey site) = true
    exact Function.update_self ..
  have keep : Executes step (pKeepTwo site).val.2 w e :=
    (ServingMotion.executes_iff site w e).2 ⟨paid,rfl⟩
  have serve : Executes step sameWord.val.2 y e :=
    (executes_append step Seeker.Coupling.motion (writeServe site) y e).2 ⟨c,move,w,write,keep⟩
  have ad : InClass C gTwo y sameWord.val := by
    refine ⟨⟨_,serve⟩,?_⟩
    change calibration gTwo (charge sameWord.val.2) ≤ _
    rw [show charge sameWord.val.2 = keys from Seeker.Coupling.cost.2.1]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  exact ⟨move,arrival,write,keep,serve,ad,srv.2.2.2.2.2.1⟩

/-- Both native knocks use only the two places already included in the service bill. -/
theorem twoKnockKeys : charge (Word.cons knock (Word.single knock)) ⊆ keys := by
  have one : keptFrag gTwo gTwo gTwo knock ⊆ keys := by
    intro r h
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
    rw [Seeker.Dispatch.keys,ServingMotion.original_records]
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  change keptFrag gTwo gTwo gTwo knock ∪ (keptFrag gTwo gTwo gTwo knock ∪ ∅) ⊆ keys
  simpa using one

/-- The preparation and both knocks start at the raw occupant itself. The writer runs at the
end of the unmodified six ticks, and the original keeper supplies the complete carried task. -/
theorem designatedService (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    let s := occTwo site
    let x : APFOne.St gTwo := (s.1,runWire twoModulators.dims retainFeedbackWire s.2)
    let y := act knock (act knock x)
    let k := Word.cons knock (Word.single knock)
    let pref := retainFeedback.append k
    let c : APFOne.St gTwo := ((y.1.1,fly (fly y.1.2)),y.2)
    let w := act (writer site) c
    let e := ServingMotion.finish w
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step pref s y ∧ y.1.2 = CornerScalar.field (-1,0) x.1.2 ∧
    InClass C gTwo y = InClass C gTwo x ∧ Executes step Seeker.Coupling.motion y c ∧
    gainPair false (c.1.2 site site) = CornerScalar.joint (0,4) TwoWays.singlet ∧
    step gTwo gTwo (writer site) c w ∧ Executes step (pKeepTwo site).val.2 w e ∧
    Executes step sameWord.val.2 y e ∧ InClass C gTwo y sameWord.val ∧
    satisfies C hr e ∧ Executes step (pref.append sameWord.val.2) s e ∧
    InClass C gTwo s ⟨gTwo,pref.append sameWord.val.2⟩ ∧
    charge (pref.append sameWord.val.2) = keys ∧
    (∀ ε, bill86 ε (pref.append sameWord.val.2) = 3 * ε) ∧
    ∀ (h : APFOne.Ctx) (u : Word Fr gTwo h),
      InClass C gTwo s ⟨h,(pref.append sameWord.val.2).append u⟩ ↔
        (∃ z, Executes step u e z) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo := by
  intro s x y k pref c w e
  have ready : Executes step pref s y :=
    (executes_append step _ _ _ _).2 ⟨x,retainedRun s,(twoKnocks109 (0,0) x).1⟩
  obtain ⟨move,arrival,write,keep,serve,ad,task⟩ := serviceAtSignedGrid C hc hr y rfl
  have run : Executes step (pref.append sameWord.val.2) s e :=
    (executes_append step _ _ _ _).2 ⟨y,ready,serve⟩
  have both : charge k ⊆ keys := twoKnockKeys
  have cost : charge sameWord.val.2 = keys := Seeker.Coupling.cost.2.1
  have allCost : charge (pref.append sameWord.val.2) = keys := by
    rw [charge_append,show charge pref = charge retainFeedback ∪ charge k from charge_append _ _,
      show charge retainFeedback = ∅ from retainedKeys,Finset.empty_union,cost,Finset.union_eq_right.mpr both]
  have budget : calibration gTwo keys ≤ cap C gTwo :=
    (ServingMotion.admitted_from_start C hc site Finset.univ).2
  have admitted : InClass C gTwo s ⟨gTwo,pref.append sameWord.val.2⟩ := by
    refine ⟨⟨_,run⟩,?_⟩
    change calibration gTwo (charge (pref.append sameWord.val.2)) ≤ _
    rwa [allCost]
  have prof := profileOnPrepared C s
  exact ⟨Set.mem_singleton _,(Seeker.Derivation.exactTask C hr).1,ready,prof.1,prof.2.2.2,move,arrival,
    write,keep,serve,ad,task,
    run,admitted,allCost,Seeker.Service097.priced97 _ allCost,
    fun _ u => suffixAfterThreeKeys C _ run allCost u⟩

end Seeker.Ring109
