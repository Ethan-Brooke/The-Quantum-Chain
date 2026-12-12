/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_distinct_anchored_homes_have_separate_full_tasks_and_native_writer_keeper_histories
title: Which home the fixed service serves and what its pair writer does to another occupied field entry
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: TheOccupantWhereTheCoupledStepLives, TurnWriter, ServingMotion, Derivation.exactTask, Paper 1 Supplement v9.28 and Paper 5 Supplement v7.33.
status: Original supplied two-modulator world.
statement: The unchanged six-tick protocol serves the full anchored task exactly at its own site. The native writer and keeper serve every separately chosen home with the complete three-address history. A pair write at one home silences the field at another home while preserving that other site's book entry.
note: Each positive arbitrary-home witness runs writeServe at its chosen site. This theorem also gives the exact full-task test for the previously named six-tick sameWord.
-/
import Theorems.Thm_APFSeeker_the_original_serving_word_keeps_the_same_input_K4_corner_at_weight_one_hundred_twenty_eight_for_four_addresses

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord)
open Seeker.Return (cls)

namespace Seeker.Anchored130

theorem heldHome (p q : V3) : dGridTwo p ∈ heldTwo q ↔ p = q := by
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with eq | mem
    · have x := congrArg (fun d : Dist gTwo => d.val (occTwo p)) eq
      change decide (TiedGrid.pairRec (0,0) p false = TiedGrid.pairRec (0,0) p false) =
        decide (TiedGrid.pairRec (0,0) q false = TiedGrid.pairRec (0,0) p false) at x
      exact Eq.symm (by simpa [TiedGrid.pairRec] using x)
    · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp mem
      have x := congrArg (fun d : Dist gTwo => d.val (ServingMotion.start p ∅)) eq
      change (dMarksTwo i).val (ServingMotion.start p ∅) =
        decide (TiedGrid.pairRec (0,0) p false = TiedGrid.pairRec (0,0) p false) at x
      simp [ServingMotion.start_side] at x
  · rintro rfl
    exact Finset.mem_insert_self _ _

theorem carriedSubset (C : NNReal) (hr : Respects C) (p q : V3) :
    (alignTwo C hr p).carried ⊆ (alignTwo C hr q).carried ↔ p = q := by
  constructor
  · intro h
    let task := (APFB06.taskEquiv (InClass C gTwo) (Delta gTwo) (hr gTwo)).symm.toEmbedding
    have hp : task (dGridTwo p) ∈ (alignTwo C hr p).carried :=
      Finset.mem_map.mpr ⟨_,Finset.mem_insert_self _ _,rfl⟩
    obtain ⟨d,hd,eq⟩ := Finset.mem_map.mp (h hp)
    have same : d = dGridTwo p := task.injective eq
    exact (heldHome p q).mp (same ▸ hd)
  · rintro rfl
    exact Finset.Subset.refl _

theorem originalWordFullAt (C : NNReal) (hr : Respects C) (q : V3) :
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr q).carried ↔ q = site :=
  ((Derivation.exactTask C hr).2.2.2 _).trans (carriedSubset C hr q site)

theorem writerAtHome (p : V3) : step gTwo gTwo (writer p) (occTwo p) (occTwo p) := by
  change TwoWaysGrid.pairOpen false (TwoWaysGrid.tiedAt p p p) ∧
    (occTwo p) =
      ((Function.update (occTwo p).1.1 (pairKey p) true,
        TwoWaysGrid.madePairF p false (TwoWaysGrid.tiedAt p)),(occTwo p).2)
  have home : TwoWaysGrid.tiedAt p p p = TwoWays.singlet := by
    simp [TwoWaysGrid.tiedAt,TwoWaysGrid.onlyAtJ]
  constructor
  · rw [home]
    change TwoWaysGrid.gainPair false TwoWays.singlet ≠ TwoWaysGrid.zeroJ
    decide
  · refine Prod.ext (Prod.ext ?_ ?_) rfl
    · funext r
      by_cases e : r = pairKey p
      · subst r
        change decide (pairKey p = pairKey p) = Function.update (occTwo p).1.1 (pairKey p) true (pairKey p)
        simp
      · exact (Function.update_of_ne e ..).symm
    · change TwoWaysGrid.onlyAtJ p p TwoWays.singlet =
        TwoWaysGrid.onlyAtJ p p (TwoWaysGrid.gainPair false (TwoWaysGrid.tiedAt p p p))
      rw [home]
      rfl

theorem writerClearsOther (p q : V3) (different : p ≠ q) {x y : St gTwo}
    (ran : step gTwo gTwo (writer p) x y) :
    y.1.2 q q = TwoWaysGrid.zeroJ ∧ y.1.1 (pairKey q) = x.1.1 (pairKey q) ∧
    (x.1.2 q q ≠ TwoWaysGrid.zeroJ → y.1.2 q q ≠ x.1.2 q q) := by
  obtain ⟨_,rfl⟩ := ran
  have zero : (act (writer p) x).1.2 q q = TwoWaysGrid.zeroJ := by
    change TwoWaysGrid.onlyAtJ p p _ q q = TwoWaysGrid.zeroJ
    simp [TwoWaysGrid.onlyAtJ,Ne.symm different]
  have distinctKeys : pairKey q ≠ pairKey p := by simpa [pairKey,TiedGrid.pairRec] using Ne.symm different
  exact ⟨zero,Function.update_of_ne distinctKeys ..,fun nz e => nz (e.symm.trans zero)⟩

theorem writerProtocol (C : NNReal) (hr : Respects C) (p : V3) :
    ∃ w : Pr gTwo, w.val = ⟨gTwo,writeServe p⟩ ∧
      w ∈ Retarget.joints C hr gTwo (alignTwo C hr p).carried := by
  let w : Pr gTwo := ⟨⟨gTwo,writeServe p⟩,by
    let gw : Word TiedGrid.Fr (0,0) (0,0) := .cons (.mkPair (0,0) p false) (TiedGrid.pKeep p).val.2
    refine ⟨⟨(0,0),gw⟩,?_,(APFMark.Words.pOf APFMark.Inside.twoModulators
      (APFMark.Inside.marksAt APFMark.Inside.twoModulators Finset.univ)).val,Subtype.property _,rfl⟩
    intro r hr'
    change r ∈ ({pairKey p} : Finset _) ∪ ({pairKey p} ∪ ∅) at hr'
    exact ⟨Sum.inr (p,false),by change r = pairKey p; simpa using hr'⟩⟩
  refine ⟨w,rfl,?_⟩
  have fee : resource gTwo w.val = resource gTwo (pKeepTwo p).val := bill_at_every_phase 0 p
  intro t ht
  obtain ⟨s,subset,⟨r,inS,reads⟩,_⟩ := ServingMotion.in_full_joint C hr p t ht
  have kept : r ∈ maint gTwo w := by
    change r ∈ resource gTwo w.val
    rw [fee]
    exact subset inS
  exact ⟨supportOf gTwo w _,fun _ hx => hx.1,⟨r,⟨kept,reads⟩,reads⟩,rfl⟩

theorem writerKeeper (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (p : V3) :
    let x := occTwo p
    let z := ServingMotion.finish x
    let w := writeServe p
    let ks := resource gTwo (pKeepTwo p).val
    (⟨gTwo,alignTwo C hr p⟩ ∈ actualJointTwo C hr p) ∧
    pKeepTwo p ∈ Retarget.joints C hr gTwo (alignTwo C hr p).carried ∧
    step gTwo gTwo (writer p) x x ∧ Executes step (pKeepTwo p).val.2 x z ∧
    (∀ t ∈ (alignTwo C hr p).carried, t.val (cls C z) = true) ∧
    Executes step w x z ∧ InClass C gTwo x ⟨gTwo,w⟩ ∧ charge w = ks ∧
    (∀ ε, Price086.bill86 ε w = 3*ε) ∧
    (∀ {h : Ctx} (u : Word Fr gTwo h), InClass C gTwo x ⟨h,w.append u⟩ ↔
      (∃ v, Executes step u z v) ∧ calibration gTwo (ks ∪ charge u) ≤ cap C gTwo) := by
  intro x z w ks
  have wr := writerAtHome p
  have keep := ServingMotion.executes_from_start p Finset.univ
  have run : Executes step w x z := ⟨x,wr,keep⟩
  have price : charge w = ks := bill_at_every_phase 0 p
  have all : ∀ t ∈ (alignTwo C hr p).carried, t.val (cls C z) = true := by
    intro t ht
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
    change d.val z = true
    rcases Finset.mem_insert.mp hd with eq | mem
    · subst d
      exact decide_eq_true rfl
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
      exact ServingMotion.finish_side x i
  refine ⟨Set.mem_singleton _,InstalledUse.full_joint_with_actual_use C hr p,wr,keep,all,run,
    ⟨⟨z,run⟩,?_⟩,price,?_,?_⟩
  · change calibration gTwo (charge w) ≤ _
    rw [price]
    exact (ServingMotion.admitted_from_start C hc p Finset.univ).2
  · intro ε
    change ε * calibration gTwo (charge w) = 3*ε
    rw [price,ServingMotion.exact_bill p,mul_comm]
  · intro h u
    simpa only [price] using Close124.fitsAfter C w run u

end Seeker.Anchored130
