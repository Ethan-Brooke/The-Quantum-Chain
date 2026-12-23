/-
name: APFSeeker_with_the_contact_left_out_one_cell_agrees_after_two_turns_of_the_second_ring_and_the_other_rings_cell_tells_it_from_the_joint
title: With the contact left out one cell agrees after two turns of the second ring, and the other ring's cell tells it from the joint
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 345 of the packet 350 to 353 (251 sources), Closet seeker/345/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 1. Leave out only the wire of the contact of Seeker 342. Each ring still makes its own forward turn on its own arrivals.
 2. For two arrivals at the second ring, the second ring's cell agrees with the joint, and the first ring's cell does not. After every list of two
    arrivals the whole paid futures of the joint and of the two rings alone differ.
 3. For every finite list, the contact and as many uses of the wire of Seeker 344 as the list has entries have the same paid futures.
 4. So a common direction of turn does not of itself give each ring the other's turn.
 Sources, in order: Omit345, Match345, Join345.
note: Said of the original two-ring occupant and its alignment (actualJointTwo, alignTwo), or of the finite inputs named. Rows 4020 and 4021 have what that occupant does not meet; so these stand as calculations on it. That the counted joint must do such a test is not claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S345_TheRunWithTheContactLeftOut
import Theorems.Thm_APFSeeker_one_crossing_at_a_settled_modulator_is_one_forward_quarter_turn_and_one_fixed_wire_gives_it_to_both_rings_from_either_side
import Theorems.Thm_APFSeeker_two_rings_that_trade_gate_contents_give_up_all_eight_in_four_turns_and_keep_the_same_paid_futures_just_when_they_start_in_phase
import Theorems.Thm_APFSeeker_a_receiver_that_keeps_all_eight_raw_joints_passes_the_full_service_and_every_renewal_and_the_old_copy_keeps_at_most_four_of_them
import Theorems.Thm_APFSeeker_one_returned_answer_that_drives_the_same_ring_round_through_either_place_needs_the_shared_turn_and_the_plain_contact_fails_the_second_place
import Definitions.Def_APFSeeker_S321_TheFourReferencesTheCancellationPanelAndTheAnswersOfOneHeldPair
import Definitions.Def_APFSeeker_S339_TheMovesOfTheAnswerThatCarryATurnOfEachMember
import Definitions.Def_APFSeeker_S331_TheTwoLinksThatSampleTheSourceAsItStands_part_1
import Definitions.Def_APFSeeker_S319_TheWiresThatWriteTheProductOrTheConjugateBeforeTheCopyAndTheRenewedService
import Definitions.Def_APFSeeker_S330_TheVisibleSignsOfARingOnTheWayToItsNextRest_part_1
import Definitions.Def_APFSib_TheRenamingOfE4sEightMarksThatExchangesItsTwoHalves
import Theorems.Thm_APFOccupant_the_raw_joint_of_two_ways_folds_onto_the_paper_6_joint_the_raw_pair_to_the_pair_both_knocks_to_its_quarter_turn_the_factor_of_two_kept_and_sibs_steps_on_it
import Theorems.Thm_APFPaper5_K1_the_two_ends_of_a_mark_make_the_wave_and_the_modulator_turns_a_quarter_for_each_crossing_of_its_input
import Theorems.Thm_APFSeeker_a_detectable_simultaneous_turn_and_any_loss_force_both_the_product_and_the_shared_turn
import Theorems.Thm_APFSeeker_a_loss_and_two_surviving_distinctions_force_the_product_even_for_arbitrary_answers
import Theorems.Thm_APFSeeker_each_step_of_the_mark_meeting_preserves_the_carried_task_and_the_complete_three_key_bill
import Theorems.Thm_APFSeeker_one_full_B06_service_yields_the_certain_control_and_an_exact_boundary_on_the_later_reading
import Theorems.Thm_APFSeeker_the_eight_paid_histories_obey_the_knock_condition_for_every_choice_of_the_last_wire

set_option autoImplicit false

namespace Seeker.Actual335
end Seeker.Actual335
namespace Astra.Apparatus316
end Astra.Apparatus316
namespace Astra.RecordRefinement316
end Astra.RecordRefinement316
namespace Seeker.Batch344
end Seeker.Batch344
namespace Seeker.Clock341
end Seeker.Clock341
namespace Seeker.Contact326
end Seeker.Contact326
namespace Seeker.Control342
end Seeker.Control342
namespace Seeker.Cycle326
end Seeker.Cycle326
namespace Seeker.Flag321
end Seeker.Flag321
namespace Seeker.History344
end Seeker.History344
namespace Seeker.Moments340
end Seeker.Moments340
namespace Seeker.Motion330
end Seeker.Motion330
namespace Seeker.Moves339
end Seeker.Moves339
namespace Seeker.Omit345
end Seeker.Omit345
namespace Seeker.Pair339
end Seeker.Pair339
namespace Seeker.Cancel321
end Seeker.Cancel321
namespace Seeker.Duty321
end Seeker.Duty321
namespace Seeker.Effects321
end Seeker.Effects321
namespace Seeker.Fifth321
end Seeker.Fifth321
namespace Seeker.Other319
end Seeker.Other319
namespace Seeker.Pack320
end Seeker.Pack320
namespace Seeker.Serial319
end Seeker.Serial319
namespace Seeker.Trial320
end Seeker.Trial320
namespace Seeker.Spread340
end Seeker.Spread340
namespace Seeker.Train342
end Seeker.Train342
namespace Seeker.Whole335
end Seeker.Whole335

namespace Seeker.Omit345
open Seeker.Cancel321
open Seeker.Effects321 Seeker.Duty321
open Seeker.Trial320
open Seeker.Other319 (mirror lead)
open Seeker.Serial319 (fine doubleRoom doubleWord)
open Seeker.Pack320 Seeker.Meet317
open Seeker.Close318
open APFOne APFPaper1.Continuation
open Seeker.Dispatch (Room)
open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132
open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316
open Seeker.Reuse116 (remaining)
open Seeker.Families090 (cellTest90)
open Astra.RecordRefinement316 Astra.Apparatus316
open APFSib.JointSheets
open Seeker.Frame194 (swapCtx exchangeRoom)
variable {t : Room} {v : Offer}
variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}
open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)
variable {y : Room}
open Cycle326 Contact326 Whole335 Actual335
open Pair339 Moves339 Flag321
open Moments340 Spread340 Clock341
open APFPaper5.K1
open Motion330 (Raw seen)
open Interface149 (Phase eight)
open SideAndRing (knock)
open Control342 (localEnd localWord)
open Seeker.Fifth321 (oldBit)

theorem readA (p : paid C hr x w s) :
    (remaining C x w ⟨gTwo,bitA⟩ ↔ (signAt s 0).2 = true) ∧
    ((signAt s 0).2 = true → paid C hr x (w.append bitA) s) := by
  have test (z : Room) : Executes step bitA s z ↔ (signAt s 0).2 = true ∧ z = s := by
    unfold bitA
    rw [Cells151.readIff]
    rfl
  have yes (e : (signAt s 0).2 = true) : paid C hr x (w.append bitA) s :=
    appendPaid p _ ((test s).mpr ⟨e,rfl⟩) p.2.2.1 (Cells151.cost (.inr 8))
  refine ⟨⟨?_,fun e => (yes e).2.1⟩,yes⟩
  intro h
  obtain ⟨⟨z,f⟩,_⟩ := (p.2.2.2.2.2 bitA).mp h
  exact ((test z).mp f).1

/-- Same feedback and four settling updates at both sites. Omit only
    the coupling wire. Each local knock still has its own forward turn. -/
theorem single (p : paid C hr x w s) (k : Fin 2) :
    paid C hr x (w.append (localWord k)) (localEnd k s) ∧
    ∀ i : Fin 2, signAt (localEnd k s) i =
      if k = i then spin (signAt s i) else signAt s i := by
  obtain ⟨r,e,_⟩ := Control342.withoutWire p k
  have g := Native342.hit p k
  have z := Held320.recoverPattern r g.1 e
  refine ⟨r,?_⟩
  intro i
  have m : signAt (localEnd k s) i = signAt (after k s) i := by
    fin_cases i
    · exact congrArg Prod.fst z
    · exact congrArg Prod.snd z
  rw [m]
  split
  · rename_i h
    subst i
    exact g.2.2.2
  · rename_i h
    exact signOther s k i (Ne.symm h)

theorem omitted (p : paid C hr x w s) (l : signAt s 0 = base) (r : signAt s 1 = base)
    (i j : Fin 2) :
    let v := localPair w i j
    let t := localEnd j (localEnd i s)
    paid C hr x v t ∧
    (remaining C x v ⟨gTwo,bitA⟩ ↔ i = 0 ∧ j = 0) ∧
    (remaining C x v ⟨gTwo,oldBit⟩ ↔ i = 1 ∧ j = 1) ∧
    (i = 0 → j = 0 → paid C hr x (v.append bitA) t) ∧
    (i = 1 → j = 1 → paid C hr x (v.append oldBit) t) := by
  intro v t
  obtain ⟨a,b⟩ := single p i
  obtain ⟨c,d⟩ := single a j
  have first : (signAt t 0).2 = true ↔ i = 0 ∧ j = 0 := by
    unfold t
    rw [d,b,l]
    fin_cases i <;> fin_cases j <;> decide
  have second : (signAt t 1).2 = true ↔ i = 1 ∧ j = 1 := by
    unfold t
    rw [d,b,r]
    fin_cases i <;> fin_cases j <;> decide
  exact ⟨c,(readA c).1.trans first,(Serial326.actualRead c).1.trans second,
    fun m n => (readA c).2 (first.mpr ⟨m,n⟩),
    fun m n => (Serial326.actualRead c).2 (second.mpr ⟨m,n⟩)⟩

end Seeker.Omit345

namespace Seeker.Match345
open Seeker.Cancel321
open Seeker.Effects321 Seeker.Duty321
open Seeker.Trial320
open Seeker.Other319 (mirror lead)
open Seeker.Serial319 (fine doubleRoom doubleWord)
open Seeker.Pack320 Seeker.Meet317
open Seeker.Close318
open APFOne APFPaper1.Continuation
open Seeker.Dispatch (Room)
open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132
open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316
open Seeker.Reuse116 (remaining)
open Seeker.Families090 (cellTest90)
open Astra.RecordRefinement316 Astra.Apparatus316
open APFSib.JointSheets
open Seeker.Frame194 (swapCtx exchangeRoom)
variable {t : Room} {v : Offer}
variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}
open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)
variable {y : Room}
open Cycle326 Contact326 Whole335 Actual335
open Pair339 Moves339 Flag321
open Moments340 Spread340 Clock341
open APFPaper5.K1
open Motion330 (Raw seen)
open Interface149 (Phase eight)
open SideAndRing (knock)
open Train342 (pin room word)
open Batch344 (mark markedRoom)
open History344 (path)

/-- The supplied count of routing sends is the length of the contact log.
    No contact detector or physical clock identification is inferred. -/
theorem coupled (p : paid C hr x w s)
    (ls : List Bool) :
    paid C hr x (word w ls) (room s ls) ∧ (room s ls).1 = s.1 ∧
    patternOf (room s ls) = Pair339.both^[ls.length] (patternOf s) := by
  induction ls using List.reverseRecOn with
  | nil => exact ⟨p,rfl,rfl⟩
  | append_singleton ls i ih =>
    obtain ⟨a,b,c⟩ := ih
    obtain ⟨d,e,f⟩ := Paid342.responds a (pin i)
    unfold word room
    rw [List.foldl_append,List.foldl_append,List.length_append,List.length_singleton,
      Function.iterate_succ_apply']
    exact ⟨d,e.trans b,f.trans (congrArg Pair339.both c)⟩

theorem allLengths (p : paid C hr x w s) (l : signAt s 0 = base) (r : signAt s 1 = base)
    (ls : List Bool) :
    let v := path (w.append mark) ls.length
    let t := Wire344.next^[ls.length] (markedRoom s)
    paid C hr x v t ∧ paid C hr x (word w ls) (room s ls) ∧
    patternOf t = patternOf (room s ls) ∧ remaining C x v = remaining C x (word w ls) := by
  intro v t
  obtain ⟨_,h,_,_,all,_⟩ := Batch344.allGates p (l.trans r.symm)
  obtain ⟨a,b,c,_⟩ := all ls.length
  obtain ⟨d,e,f⟩ := coupled p ls
  have eq := c.trans f.symm
  exact ⟨a,d,eq,(Held320.samePattern a d (b.trans e.symm) eq).2.1⟩

end Seeker.Match345

namespace Seeker.Join345
open Seeker.Cancel321
open Seeker.Effects321 Seeker.Duty321
open Seeker.Trial320
open Seeker.Other319 (mirror lead)
open Seeker.Serial319 (fine doubleRoom doubleWord)
open Seeker.Pack320 Seeker.Meet317
open Seeker.Close318
open APFOne APFPaper1.Continuation
open Seeker.Dispatch (Room)
open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132
open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316
open Seeker.Reuse116 (remaining)
open Seeker.Families090 (cellTest90)
open Astra.RecordRefinement316 Astra.Apparatus316
open APFSib.JointSheets
open Seeker.Frame194 (swapCtx exchangeRoom)
variable {t : Room} {v : Offer}
variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}
open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)
variable {y : Room}
open Cycle326 Contact326 Whole335 Actual335
open Pair339 Moves339 Flag321
open Moments340 Spread340 Clock341
open APFPaper5.K1
open Motion330 (Raw seen)
open Interface149 (Phase eight)
open SideAndRing (knock)
open Omit345
open Train342 (word room)
open Control342 (localEnd)
open Seeker.Fifth321 (oldBit)

theorem two (p : paid C hr x w s) (h : patternOf s = ((true,true),(true,true))) :
    bothReads C hr x w s := by
  have a : (signAt s 0).2 = true := congrArg (fun z : Pattern => z.1.2) h
  have b : (signAt s 1).2 = true := congrArg (fun z : Pattern => z.2.2) h
  have m := (readA p).2 a
  exact ⟨p,(readA p).1.mpr a,(Serial326.actualRead p).1.mpr b,m,(Serial326.actualRead m).2 b⟩

theorem compareTwo (p : paid C hr x w s) (l : signAt s 0 = base) (r : signAt s 1 = base)
    (i j : Bool) : test C hr x w s i j := by
  unfold test; intro u v a b z t
  obtain ⟨q,m,h,e⟩ := Match345.allLengths p l r [i,j]
  have d := (Match345.coupled p [i,j]).2.2
  have initial : patternOf s = (base,base) := Prod.ext l r
  rw [initial] at d
  have both : patternOf (room s [i,j]) = ((true,true),(true,true)) := d
  have g := two m both
  obtain ⟨c,f,k,o,n⟩ := omitted p l r a b
  refine ⟨g,two q (h.trans both),e,c,f,k,o,n,?_⟩
  intro same
  have eq0 : a = 0 := (f.mp ((Iff.of_eq (congrFun same ⟨gTwo,bitA⟩)).mpr g.2.1)).1
  have eq1 : a = 1 := (k.mp ((Iff.of_eq (congrFun same ⟨gTwo,oldBit⟩)).mpr g.2.2.1)).1
  exact (by decide : (0 : Fin 2) ≠ 1) (eq0.symm.trans eq1)

theorem named (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
    let hr := respects hc
    let x := start site b named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧ Executes step sameWord.val.2 x (flatFinish named83) ∧
    step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
    cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) (flatFinish named83) ∧
    satisfies C hr (flatFinish named83) ∧
    paid C hr x serveThenSettle89 (afterService89 named83) ∧
    ∃ (extra : Offer) (s : Room),
      let w := serveThenSettle89.append extra
      paid C hr x w s ∧ s.1 = (afterService89 named83).1 ∧
      signAt s 0 = (false,false) ∧ signAt s 1 = (false,false) ∧
      Batch344.full C hr x w s ∧ (∀ i j, test C hr x w s i j) ∧
      ∀ ls : List Bool, remaining C x (History344.path (w.append Batch344.mark) ls.length) =
        remaining C x (word w ls) := by
  intro hr x
  obtain ⟨a,d,g,t,wr,cl,keep,task,first,extra,s,p,e,l,r,_⟩ := Result342.named C hc b
  exact ⟨a,d,g,t,wr,cl,keep,task,first,extra,s,p,e,l,r,Batch344.allGates p (l.trans r.symm),
    compareTwo p l r,fun ls => (Match345.allLengths p l r ls).2.2.2⟩

end Seeker.Join345
