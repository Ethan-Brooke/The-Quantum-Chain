/-
APF Foundation Ledger — theorem candidate, 2026-12-10.
name: APFSeeker_a_cell_two_control_from_the_original_occupant_serves_after_its_two_knocks_separate_the_profiles
title: A second wire on the same original occupant gives a cell-two test that separates the profiles pre-service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The original OneWorld knock, the one-ring reading theorem, and Builder row 611's original cell-two continuation.
status: A chosen wire and a positive read in the supplied original world.
statement: Both feedbacks and the listed forms survive the preparation. The next two native knocks turn a positive cell-two read into a negative one on the same grid.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheWireThatMarksOneRingCellAndKeepsBothFeedbacks
import Theorems.Thm_APFSeeker_the_original_serving_word_runs_on_the_twice_knocked_designated_occupant

set_option autoImplicit false
namespace Seeker.Ring109

open LawsOfForm APFPaper1.Continuation APFPaper6 APFOne APFOne.OccupiedFlight
open APFMark.Inside APFMark.Wired APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (keys)
open Seeker.Derivation (sameWord)
open Seeker.Price086 (bill86)
open Seeker.Return (satisfies)
open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)

/-- The control costs no address, since it preserves both place sides on every input. -/
theorem cellTwoPrice : charge cellTwoPrep = ∅ := by
  classical
  have hw : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators cellTwoWire) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨_,_,_,m,ne⟩ := Finset.mem_filter.mp hi
    apply ne
    fin_cases i <;> rfl
  change (APFMark.Words.keptFrag twoModulators twoModulators twoModulators
    (.wire twoModulators cellTwoWire)).map (inrE gTwo) ∪ ∅ = ∅
  rw [hw]
  simp

/-- The original place forms, feedback forms and grid survive the preparation. The marked
interior cell admits the same old-key test that is impossible after the two knocks. -/
theorem cellTwoControl (C : NNReal) (s : APFOne.St gTwo) :
    let x : APFOne.St gTwo := (s.1,runWire twoModulators.dims cellTwoWire s.2)
    let y := act knock (act knock x)
    Executes step cellTwoPrep s x ∧ InClass C gTwo s ⟨gTwo,cellTwoPrep⟩ ∧
    x.2.1 = s.2.1 ∧ x.2.2 0 = s.2.2 0 ∧ x.2.2 9 = s.2.2 9 ∧
    value (x.2.2 2) = true ∧ value (y.2.2 2) = false ∧
    InClass C gTwo x ⟨gTwo,cellTest90 2⟩ ∧ ¬InClass C gTwo y ⟨gTwo,cellTest90 2⟩ ∧
    charge (cellTest90 2) ⊆ keys ∧ InClass C gTwo y ≠ InClass C gTwo x := by
  intro x y
  have go : Executes step cellTwoPrep s x := ⟨_,⟨trivial,rfl⟩,rfl⟩
  have ad : InClass C gTwo s ⟨gTwo,cellTwoPrep⟩ := by
    refine ⟨⟨_,go⟩,?_⟩
    change calibration gTwo (charge cellTwoPrep) ≤ cap C gTwo
    rw [cellTwoPrice]
    simp [APFOne.calibration]
  have proj (m : APFMark.Inside.St twoModulators) :
      readsCell (firstOf (knockFirst (knockSecond m))) =
      APFPaper5.K1.SideAndRing.knock (readsCell (firstOf m)) := by
    rw [(a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part _).1,
      (a_knock_of_the_second_place_is_a_knock_of_its_part_and_leaves_the_other_part _).2,
      a_knock_given_the_cell_reads_as_the_archives_knock]
  have rx : readsCell (firstOf x.2) =
      (value (s.2.2 0), fun j : Fin 8 => decide (j.val = 1)) := by
    refine Prod.ext ?_ ?_
    · rfl
    · funext j
      fin_cases j <;> rfl
  have seen : value (x.2.2 2) = true := rfl
  have gone : value (y.2.2 2) = false := by
    change (readsCell (firstOf (knockFirst (knockSecond (knockFirst (knockSecond x.2)))))).2 1 = false
    rw [proj,proj,rx]
    cases value (s.2.2 0) <;> decide +kernel
  have yes := (cellTestRuns90 C x 2).mpr seen
  have no : ¬InClass C gTwo y ⟨gTwo,cellTest90 2⟩ := fun v =>
    Bool.noConfusion (gone.symm.trans ((cellTestRuns90 C y 2).mp v))
  exact ⟨go,ad,by funext i; fin_cases i <;> rfl,rfl,rfl,seen,gone,yes,no,cellTestKeys90 2,
    fun same => no (same ▸ yes)⟩

/-- A complete control history from the very same occupied start, with the same grid,
the two native knocks, the original service, the carried task and the entire bill. -/
theorem designatedControl (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    let s := occTwo site
    let x : APFOne.St gTwo := (s.1,runWire twoModulators.dims cellTwoWire s.2)
    let y := act knock (act knock x)
    let k := Word.cons knock (Word.single knock)
    let pref := cellTwoPrep.append k
    let c : APFOne.St gTwo := ((y.1.1,LoadedInlet.fly (LoadedInlet.fly y.1.2)),y.2)
    let w := act (writer site) c
    let e := ServingMotion.finish w
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step pref s y ∧ y.1.2 = CornerScalar.field (-1,0) x.1.2 ∧
    InClass C gTwo s ⟨gTwo,cellTwoPrep.append (cellTest90 2)⟩ ∧
    ¬InClass C gTwo s ⟨gTwo,pref.append (cellTest90 2)⟩ ∧
    InClass C gTwo y ≠ InClass C gTwo x ∧
    Executes step Seeker.Coupling.motion y c ∧
    TwoWaysGrid.gainPair false (c.1.2 site site) = CornerScalar.joint (0,4) TwoWays.singlet ∧
    step gTwo gTwo (writer site) c w ∧ Executes step (pKeepTwo site).val.2 w e ∧
    Executes step sameWord.val.2 y e ∧ InClass C gTwo y sameWord.val ∧
    satisfies C hr e ∧ Executes step (pref.append sameWord.val.2) s e ∧
    InClass C gTwo s ⟨gTwo,pref.append sameWord.val.2⟩ ∧ charge (pref.append sameWord.val.2) = keys ∧
    (∀ ε, bill86 ε (pref.append sameWord.val.2) = 3*ε) ∧
    ∀ (h : APFOne.Ctx) (u : Word Fr gTwo h),
      InClass C gTwo s ⟨h,(pref.append sameWord.val.2).append u⟩ ↔
      (∃ z, Executes step u e z) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo := by
  intro s x y k pref c w e
  obtain ⟨prep,_,_,_,_,_,_,seen,missing,_,different⟩ := cellTwoControl C s
  have ready : Executes step pref s y :=
    (executes_append step _ _ _ _).mpr ⟨x,prep,(twoKnocks109 (0,0) x).1⟩
  have positive : InClass C gTwo s ⟨gTwo,cellTwoPrep.append (cellTest90 2)⟩ := by
    obtain ⟨⟨z,read⟩,paid⟩ := seen
    refine ⟨⟨z,(executes_append step _ _ _ _).mpr ⟨x,prep,read⟩⟩,?_⟩
    change APFOne.calibration gTwo (charge (cellTwoPrep.append (cellTest90 2))) ≤ APFOne.cap C gTwo
    rw [charge_append,cellTwoPrice,Finset.empty_union]
    exact paid
  have negative : ¬InClass C gTwo s ⟨gTwo,pref.append (cellTest90 2)⟩ := by
    rintro ⟨⟨z,allRun⟩,budget⟩
    obtain ⟨t,head,tail⟩ := (executes_append step _ _ _ _).mp allRun
    have eq := (Seeker.Pair083.reached83 pref head).symm.trans (Seeker.Pair083.reached83 pref ready)
    subst t
    apply missing
    refine ⟨⟨z,tail⟩,?_⟩
    change calibration gTwo (charge (pref.append (cellTest90 2))) ≤ cap C gTwo at budget
    rw [charge_append] at budget
    exact le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_right)) budget
  obtain ⟨move,arrive,write,keep,serve,ad,task⟩ := serviceAtSignedGrid C hc hr y rfl
  have run : Executes step (pref.append sameWord.val.2) s e :=
    (executes_append step _ _ _ _).mpr ⟨y,ready,serve⟩
  have serviceCost : charge sameWord.val.2 = keys := Seeker.Coupling.cost.2.1
  have cost : charge (pref.append sameWord.val.2) = keys := by
    rw [charge_append,show charge pref = charge cellTwoPrep ∪ charge k from charge_append _ _,
      cellTwoPrice,Finset.empty_union,serviceCost,Finset.union_eq_right.mpr twoKnockKeys]
  have admitted : InClass C gTwo s ⟨gTwo,pref.append sameWord.val.2⟩ := by
    refine ⟨⟨e,run⟩,?_⟩
    change APFOne.calibration gTwo (charge (pref.append sameWord.val.2)) ≤ APFOne.cap C gTwo
    rw [cost]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  exact ⟨Set.mem_singleton _,(Seeker.Derivation.exactTask C hr).1,ready,actualNegative x,
    positive,negative,different,move,arrive,write,keep,serve,ad,task,run,admitted,cost,
    Seeker.Service097.priced97 _ cost,fun _ u => suffixAfterThreeKeys C _ run cost u⟩

end Seeker.Ring109
