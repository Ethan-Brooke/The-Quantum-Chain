/-
APF Foundation Ledger — private research, Seeker 230
name: APFSeeker_the_two_table_tally_flight_feeds_the_original_write_and_keeps_the_whole_bill
title: The literal first tick and the remaining five reach the original projection and full service on the same three-key history
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 562 and 564, APFOccupant.AnyRings, APFSib.Links and Seeker 228.
statement: The literal first tick and the remaining five reach the original projection and full service on the same three-key history. The links and product preparations are supplied.
note: No lane. No claim that the ring families are installed, that the stored marks supply them or that a counted premise is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_product_enters_the_held_tallies_at_the_first_tick_but_not_before

set_option autoImplicit false

namespace Seeker.Held230

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid
open APFSib.Links APFOne.Quarter

open APFPaper1.Continuation APFOne
open APFOne.OccupiedFlight (charge)
open APFOne.FirstPairRecord (start rawJoint)
open APFOne.TicksBeforePair (site)
open APFOne.TurnWriter (writer)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (Room keys)
open Seeker.Price086 (bill86)
open Seeker.Derivation (sameWord met qJoint)
open Seeker.Tube038 (seat T)
open Seeker.Return228 (cut made kept keptEnd init launched)

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (b : Bool) (k : Fin 2) :
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord ∈ qJoint C hq (Seeker.Derivation.family C hr hq) ∧
    Tube038.serveT C hr hq T (start site b named83) ∧
    Executes stepQO sameWord.val.2 (init b) (seat T (keptEnd b named83)) ∧
    InClassQO C gTwo (init b) sameWord.val ∧
    (∃ f : Store,
      stepQO gTwo ((0,1),APFMark.Inside.twoModulators)
        (.grid _ (.tick2 (0,0))) (init b) ((((fun _ => false),field f),T,T),named83) ∧
      field (run T lastFive f) = (cut b named83).1.2 ∧
      gainPair false (field (run T lastFive f) site site) = kept b ∧
      stepQO gTwo gTwo (writer site) (seat T (cut b named83)) (seat T (made b named83)) ∧
      (made b named83).1.2 site site = kept b) ∧
    Executes stepQO (Knock132.wholeWord k) (init b) (seat T (launched b k)) ∧
    Return.satisfies C hr (launched b k) ∧ charge (Knock132.wholeWord k) = keys ∧
    (∀ ε, bill86 ε (Knock132.wholeWord k) = 3 * ε) ∧
    InClassQO C gTwo (init b) ⟨gTwo,Knock132.wholeWord k⟩ ∧
    ∀ {t : APFOne.Ctx} (v : Word APFOne.Fr gTwo t),
      InClassQO C gTwo (init b) ⟨t,(Knock132.wholeWord k).append v⟩ ↔
      (∃ z, Executes stepQO v (seat T (launched b k)) z) ∧
      calibration gTwo (keys ∪ charge v) ≤ cap C gTwo := by
  obtain ⟨a,o,q,s,_,_,cell,ex,adm,_,_,runK,task,ky,pay,allowed,next⟩ :=
    Return228.atLaunch C hc hr hq b k
  obtain ⟨f,h⟩ := enter T b
  have eq : field (run T lastFive f) = (cut b named83).1.2 := throughFive T b f h
  refine ⟨a,o,q,s,ex,adm,⟨f,?_,eq,?_,(Return228.server b named83).2.1,cell⟩,
    runK,task,ky,pay,allowed,next⟩
  · rw [h]
    exact ⟨trivial,rfl⟩
  · rw [eq]
    exact Return227.originalAlone b

end Seeker.Held230
