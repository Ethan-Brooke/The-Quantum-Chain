/-
APF Foundation Ledger — private research, Seeker 239
name: APFSeeker_the_unturned_companion_on_the_original_served_trial_and_the_one_step_control
title: The original service and a real before and after sign test leave the two reference comparisons undecidable by admission
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 191, 200 and 221, K4 row 2272, Seeker 238.
statement: The original service and a real before and after sign test leave the two reference comparisons undecidable by admission.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_no_nonzero_covariant_reference_remains_unturned_in_the_field_and_the_complete_marks_cannot_supply_the_comparison

set_option autoImplicit false

namespace Seeker.Raw239

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf thenWire)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Domain089 (context89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Knock132 Seeker.Self232 Seeker.Keep233
open Seeker.Hand234
open Seeker.Join235
open Seeker.Factor236 APFOccupant.AnyRings
open APFMark.Inside (signZ)
open Seeker.Link237
open APFPaper6.TwoWaysGrid (JField tickSecond)
open Seeker.Dual238
open APFMark.Inside (knockFirstWire knockSecondWire knockFirst knockSecond)

/-- The ordered sign is obtained by a positive test at both ends of
each execution. The relative number is evaluated on the resulting room. -/
theorem named239 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (v : Bool) :
    let x := start site v named83
    let s := afterService89 named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ InClass C gTwo x sameWord.val ∧
    Executes step Coupling.trial x (flatFinish named83) ∧
    step gTwo gTwo (writer site) (flatCut v named83) (flatWrite named83) ∧
    cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) (flatFinish named83) ∧
    satisfies C hr (flatFinish named83) ∧
    Executes step Load084.sweep84 (flatFinish named83) s ∧ charge Load084.sweep84 = ∅ ∧
    paid C hr x serveThenSettle89 s ∧
    ∃ (u : Word Fr gTwo gTwo) (t : Room),
      let prep := serveThenSettle89.append u
      let w := (prep.append (dial 1 true origin)).append sail
      let r := witnessAt t
      let test := inspectSign 0 origin
      let m := inspected 0 origin r
      let l := ((w.append test).append (response 0)).append test
      let b := ((w.append test).append (substitute (response 0))).append test
      let y := inspected 0 origin (pressed 0 true m)
      let z := inspected 0 origin (pressed 0 false m)
      paid C hr x prep t ∧ initial t ∧ paid C hr x w r ∧
      amplitude r = (⟨0,4⟩ : GaussianInt) ∧ offeredNumber r 0 = (⟨1,1⟩ : GaussianInt) ∧
      paid C hr x (w.append test) m ∧ signAt m 0 = origin ∧ signAt (beat true m) 0 ≠ origin ∧
      paid C hr x l y ∧ paid C hr x b z ∧
      signAt y 0 = origin ∧ signAt z 0 = origin ∧
      y = rotate gTwo z ∧ cls C y = cls C z ∧
      referenceAnswer 0 y = (⟨-4,4⟩ : GaussianInt) ∧
      referenceAnswer 0 z = (⟨4,4⟩ : GaussianInt) ∧
      (∀ {d : Ctx} (f : Word Fr gTwo d),
        InClass C gTwo x ⟨d,l.append f⟩ ↔ InClass C gTwo x ⟨d,b.append f⟩) ∧
      ¬ ∃ D : (APFPaper6.TiedGrid.Rc → Bool) → Memory → (WordFrom Fr gTwo → Prop) → GaussianInt,
        D y.1.1 y.2 (InClass C gTwo y) = referenceAnswer 0 y ∧
        D z.1.1 z.2 (InClass C gTwo z) = referenceAnswer 0 z := by
  intro x s
  obtain ⟨owner,mem,word,ad,run,write,carrier,keep,full,sweep,free,p⟩ := launch C hc hr v
  obtain ⟨u,t,q,_,h⟩ := prepare p (originalGain named83)
  obtain ⟨r,sg,_,g⟩ := firstLeg q h 0 1 (by decide) origin
  have gain : amplitude (witnessAt t) = (⟨0,4⟩ : GaussianInt) := g.trans (by decide)
  have num : offeredNumber (witnessAt t) 0 = (⟨1,1⟩ : GaussianInt) :=
    (readsOwn _ _).trans ((congrArg localNumber sg).trans (by decide))
  have startRef : referenceAnswer 0 (witnessAt t) = (⟨4,4⟩ : GaussianInt) := by
    rw [referenceAnswer,gain,num]
    decide
  obtain ⟨before,atStart,changeAtFirst,left,right,sy,sz,eq,cl,fy,fz,diff,all⟩ :=
    bracket r 1 0 (by decide) origin sg
  refine ⟨owner,mem,word,ad,run,write,carrier,keep,full,sweep,free,p,u,t,q,h,r,gain,num,
    before,atStart,changeAtFirst,left,right,sy,sz,eq,cl,?_,fz.trans startRef,all,?_⟩
  · exact fy.trans ((congrArg (quarter * ·) startRef).trans (by decide))
  · apply noDecoder C 0 _ _ eq
    intro e
    exact (by decide : (⟨0,4⟩ : GaussianInt) ≠ 0) (gain.symm.trans (diff.mp e))

end Seeker.Raw239
