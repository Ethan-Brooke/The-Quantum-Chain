/-
name: APFSeeker_a_wire_that_finishes_at_its_first_joint_rest_after_two_exchanges_and_a_proof_that_a_mismatch_in_both_rings_before_each_leaves_one
title: A wire that finishes at its first joint rest after two exchanges, and a proof that a mismatch in both rings before each leaves one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 347 of the packet 350 to 353 (251 sources), Closet seeker/347/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 1. A second fixed exchange, used twice, first brings both rings to rest at the second use. One ring still shows a waiting turn between the two, so a check of
    that ring lets both run and stops a third. Its settled paid futures are those of the single exchange, after every finite list.
 2. A positive read between the two tells them apart.
 3. Take any one to one renaming of the sixteen gates of two rings, repeated any number of times with the drives fixed. If both rings show a waiting
    turn before each use, from all four common phases, and the end is one quarter turn of each, forward or back, then it was used just once.
 4. Which way round is not settled by this: the reversed renaming passes the same check and has other settled answers.
 Sources, in order: Gate347, Wire347, Split347, Paid347, Columns347, Twin347, Pair347, Square347, Clock347, Both347, Events347, Result347.
note: Said of the original two-ring occupant and its alignment (actualJointTwo, alignTwo), or of the finite inputs named. Rows 4020 and 4021 have what that occupant does not meet; so these stand as calculations on it. That the counted joint must do such a test is not claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S347_TheSplitExchangeAndTheRenamingsOfSixteenGates
import Theorems.Thm_APFSeeker_one_three_five_or_nine_exchanges_can_follow_one_turn_at_one_bill_and_a_check_for_a_waiting_turn_before_each_leaves_just_one
import Theorems.Thm_APFSeeker_two_fixed_links_that_sample_the_source_start_the_other_ring_at_the_second_or_at_the_fourth_update_with_the_same_settled_futures_part_1
import Theorems.Thm_APFSeeker_one_crossing_at_a_settled_modulator_is_one_forward_quarter_turn_and_one_fixed_wire_gives_it_to_both_rings_from_either_side
import Theorems.Thm_APFSeeker_two_rings_that_trade_gate_contents_give_up_all_eight_in_four_turns_and_keep_the_same_paid_futures_just_when_they_start_in_phase
import Theorems.Thm_APFSeeker_the_first_change_a_ring_shows_is_forward_and_a_joint_whose_first_settled_answer_is_backward_has_already_shown_the_forward_one_part_1
import Theorems.Thm_APFSeeker_a_receiver_that_keeps_all_eight_raw_joints_passes_the_full_service_and_every_renewal_and_the_old_copy_keeps_at_most_four_of_them
import Definitions.Def_APFSeeker_S339_TheMovesOfTheAnswerThatCarryATurnOfEachMember
import Definitions.Def_APFSeeker_S321_TheFourReferencesTheCancellationPanelAndTheAnswersOfOneHeldPair
import Definitions.Def_APFSeeker_S319_TheWiresThatWriteTheProductOrTheConjugateBeforeTheCopyAndTheRenewedService
import Definitions.Def_APFSib_HeldOnADistinctionRelativeToTheOccupantsRecords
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
namespace Seeker.Clock341
end Seeker.Clock341
namespace Seeker.Columns347
end Seeker.Columns347
namespace Seeker.Contact326
end Seeker.Contact326
namespace Seeker.Cycle326
end Seeker.Cycle326
namespace Seeker.Cycle331
end Seeker.Cycle331
namespace Seeker.Events347
end Seeker.Events347
namespace Seeker.Flag321
end Seeker.Flag321
namespace Seeker.Gate347
end Seeker.Gate347
namespace Seeker.Moments340
end Seeker.Moments340
namespace Seeker.Motion330
end Seeker.Motion330
namespace Seeker.Moves339
end Seeker.Moves339
namespace Seeker.Native331
end Seeker.Native331
namespace Seeker.Orbit344
end Seeker.Orbit344
namespace Seeker.Paid347
end Seeker.Paid347
namespace Seeker.Pair339
end Seeker.Pair339
namespace Seeker.Pair347
end Seeker.Pair347
namespace Seeker.Port331
end Seeker.Port331
namespace Seeker.Cancel321
end Seeker.Cancel321
namespace Seeker.Duty321
end Seeker.Duty321
namespace Seeker.Effects321
end Seeker.Effects321
namespace Seeker.Other319
end Seeker.Other319
namespace Seeker.Pack320
end Seeker.Pack320
namespace Seeker.Serial319
end Seeker.Serial319
namespace Seeker.Trial320
end Seeker.Trial320
namespace Seeker.Sense331
end Seeker.Sense331
namespace Seeker.Split347
end Seeker.Split347
namespace Seeker.Spread340
end Seeker.Spread340
namespace Seeker.Swap344
end Seeker.Swap344
namespace Seeker.Train342
end Seeker.Train342
namespace Seeker.Twin347
end Seeker.Twin347
namespace Seeker.Whole335
end Seeker.Whole335
namespace Seeker.Wire342
end Seeker.Wire342
namespace Seeker.Wire344
end Seeker.Wire344
namespace Seeker.Wire346
end Seeker.Wire346
namespace Seeker.Wire347
end Seeker.Wire347

namespace Seeker.Gate347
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
open Native331 Port331
open Wire342 (request pendingBit)
open Wire346 (walk)
open Swap344 (readAt)
open Return304 (push instruction oneWire runOne)
open APFMark.Inside (a_listed_cell_drawn_is_that_cell)

theorem device (s : Room) : runWith mark s (tap s) := by
  refine ⟨runOne _ _,?_,rfl,funext (a_listed_cell_drawn_is_that_cell twoModulators.dims s.2)⟩
  change keptFrag gTwo gTwo gTwo (oneWire probe) ∪ ∅ ⊆ _
  rw [Finset.union_empty]
  exact Dispatch.wireCost _

theorem exposes (s : Room) : value ((tap s).2.2 9) = pendingBit (readAt s 1) := by
  change readE s (request 11 15 19) = _
  simp only [request,flipBit,inv]
  rfl

theorem other (s : Room) (j : Fin 18) (e : j ≠ 9) : (tap s).2.2 j = s.2.2 j := by
  fin_cases j <;> first | rfl | contradiction

theorem back (s : Room) : value ((unlock s).2.2 9) = value (s.2.2 9) := by
  rw [unlock,exposes]
  change (value ((tap s).2.2 9) != (!(value ((tap s).2.2 13) != value ((tap s).2.2 17)))) = _
  rw [exposes]
  change ((value (s.2.2 9) != (!(value (s.2.2 13) != value (s.2.2 17)))) !=
    (!(value (s.2.2 13) != value (s.2.2 17)))) = _
  cases value (s.2.2 9) <;> cases value (s.2.2 13) <;> cases value (s.2.2 17) <;> rfl

theorem after (s : Room) (j : Fin 18) (h : j ≠ 9) : (unlock s).2.2 j = s.2.2 j :=
  (other _ _ h).trans (other _ _ h)

theorem read (s t : Room) :
    Executes step checkPin (tap s) t ↔ pendingBit (readAt s 1) = true ∧ t = tap s := by
  unfold checkPin
  rw [Cells151.readIff,← exposes]
  rfl

theorem passes (s : Room) (h : pendingBit (readAt s 1) = true) :
    runWith check s (unlock s) :=
  glue (glue (device s) (show runWith checkPin (tap s) (tap s) from
    ⟨(read s _).mpr ⟨h,rfl⟩,Cells151.cost _,rfl,rfl⟩)) (device _)

theorem necessary (s t : Room) (e : Executes step check s t) :
    pendingBit (readAt s 1) = true := by
  obtain ⟨y,a,_⟩ := (executes_append step _ _ _ _).mp e
  obtain ⟨u,b,c⟩ := (executes_append step _ _ _ _).mp a
  obtain ⟨_,⟨_,rfl⟩,rfl⟩ := b
  exact ((read s _).mp c).1

theorem remains (s : Room) : readAt (Gate346.unlock s) 1 = readAt s 1 := by
  refine Prod.ext (congrArg value (Gate346.after s 9 (by decide))) ?_
  funext i
  have e := congrArg value (Gate346.after s (Wire344.index true i) (Routes344.nonpin true i).1)
  fin_cases i <;> exact e

theorem asks (s : Room) (a : pendingBit (readAt s 0) = true)
    (b : pendingBit (readAt s 1) = true) : runWith both s (release s) :=
  glue (Gate346.passes s a) (passes _ (by rw [remains]; exact b))

theorem needs (s t : Room) (e : Executes step both s t) :
    pendingBit (readAt s 0) = true ∧ pendingBit (readAt s 1) = true := by
  obtain ⟨u,a,b⟩ := (executes_append step _ _ _ _).mp e
  have m := Gate346.necessary s u a
  have z := Prediction312.uniqueEnd _ a (Gate346.passes s m).1
  subst u
  refine ⟨m,?_⟩
  have g := necessary _ _ b
  rw [remains] at g
  exact g

end Seeker.Gate347

namespace Seeker.Wire347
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
open Native331 Swap344
open Return304 (push instruction oneWire runOne)
open APFMark.Inside (a_listed_cell_drawn_is_that_cell)
open Wire344 (index atGate)
open Wire342 (pendingBit)
open Orbit344 (src)

theorem legal (s : Room) : runWith send s (move s) := by
  refine ⟨runOne _ _,?_,rfl,funext (a_listed_cell_drawn_is_that_cell twoModulators.dims s.2)⟩
  change keptFrag gTwo gTwo gTwo (oneWire wire) ∪ ∅ ⊆ _
  rw [Finset.union_empty]
  exact Dispatch.wireCost _

theorem bijective : Function.Bijective address := by
  have t (i : Fin 18) : address^[8] i = i := by fin_cases i <;> rfl
  exact ⟨(show Function.LeftInverse (address^[7]) address from fun i => t i).injective,
    (show Function.RightInverse (address^[7]) address from fun i =>
      (Function.iterate_succ_apply' address 7 i).symm.trans (t i)).surjective⟩

theorem switches (s : Room) (b : Bool) (i : Fin 8) :
    atGate (move s) b i = atGate s (!b) (if forward b i then src i else i) := by
  cases b <;> fin_cases i <;> rfl

theorem returns (s : Room) (b : Bool) (i : Fin 8) :
    atGate (move (move s)) b i = atGate s b (src i) := by
  cases b <;> fin_cases i <;> rfl

theorem iffStep (s t : Room) :
    Executes step unitWord s t ↔ pendingBit (readAt s 0) = true ∧ t = one s := by
  have run (h : pendingBit (readAt s 0) = true) : runWith unitWord s (one s) :=
    glue (Gate346.passes s h) (legal _)
  constructor
  · intro e
    obtain ⟨u,a,_⟩ := (executes_append step _ _ _ _).mp e
    have h := Gate346.necessary _ _ a
    exact ⟨h,Prediction312.uniqueEnd _ e (run h).1⟩
  · rintro ⟨h,rfl⟩
    exact (run h).1

theorem checked (s : Room) (h : pendingBit (readAt s 0) = true) : runWith unitWord s (one s) :=
  glue (Gate346.passes s h) (legal _)

theorem exactForms (s : Room) (b : Bool) (i : Fin 8) :
    atGate (one s) b i = atGate s (!b) (if forward b i then src i else i) := by
  rw [one,switches]
  exact Gate346.after _ _ (Routes344.nonpin _ _).1

theorem two (s : Room) (b : Bool) (i : Fin 8) :
    atGate (one (one s)) b i = atGate s b (src i) := by
  rw [exactForms,exactForms]
  cases b <;> fin_cases i <;> rfl

theorem drive (s : Room) (i : Fin 2) :
    (readAt (one s) i).1 = (readAt s i).1 := by
  fin_cases i
  · exact Gate346.back s
  · exact congrArg value (Gate346.after s 9 (by decide))

end Seeker.Wire347

namespace Seeker.Split347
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
open Wire347 Swap344 Native331
open Wire342 (pendingBit)
open Orbit344 (src)
open Wire346 (sample incoming)
open Sense331 (trigger)
open Cycle331 (Rings)

theorem actions (s : Room) :
    rings (one s) =
      (((rings s).1.1,(part false (rings s).2).2),((rings s).2.1,(part true (rings s).1).2)) := by
  refine Prod.ext (Prod.ext (drive s 0) ?_) (Prod.ext (drive s 1) ?_)
  · funext i
    have e := congrArg value (exactForms s false i)
    fin_cases i <;> exact e
  · funext i
    have e := congrArg value (exactForms s true i)
    fin_cases i <;> exact e

theorem trace (r : Raw) (h : held r) :
    pendingBit (split r).1 = true ∧ pendingBit (split r).2 = false ∧
    (¬ held (split r).1) ∧ (¬ held (split r).2) ∧
    seen (split r).1 = seen r ∧ seen (split r).2 = seen (knock r) := by
  obtain ⟨i,rfl⟩ := Motion330.state r h
  rw [Orbit344.shift _ h]
  unfold held
  fin_cases i <;> decide

theorem join (s : Room) (r : Raw) (h : held r) (a : rings s = split r) :
    rings (one s) = (knock r,knock r) := by
  rw [actions,a,Orbit344.shift _ h]
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_) <;> funext i <;> fin_cases i <;> rfl

theorem halfway (p : paid C hr x w s) (g : synced s) (k : Fin 2) :
    runWith (stage k) s (half k s) ∧
    rings (half k s) = split (readAt s 0) := by
  refine ⟨glue (Wire346.sampled p k).1 (checked _ (Once346.starts p k)),?_⟩
  have e : rings (sample k s) = (trigger (readAt s 0),trigger (readAt s 0)) := by
    refine (Flow342.receive p k).2.1.trans (Prod.ext rfl ?_)
    exact congrArg trigger g.symm
  rw [half,actions,e]
  rfl

theorem finish (p : paid C hr x w s) (g : synced s) (k : Fin 2) :
    runWith (packet k) s (doneAt k s) ∧
    rings (doneAt k s) = (knock (readAt s 0),knock (readAt s 0)) := by
  obtain ⟨a,b⟩ := halfway p g k
  have h := p.2.2.1.2.2 0
  refine ⟨glue a (checked _ ?_),join _ _ h b⟩
  exact (congrArg (fun z : Rings => pendingBit z.1) b).trans (trace _ h).1

end Seeker.Split347

namespace Seeker.Paid347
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
open Native331 Wire347 Split347 Swap344
open Wire346 (incoming sample)
open Wire342 (pendingBit)
open Cycle331 (Rings)

theorem blocked (t : Room) (h : held (readAt t 0)) :
    ¬ ∃ z, Executes step unitWord t z := by
  rintro ⟨z,e⟩
  exact Bool.false_ne_true ((Wire342.pending _ h).1.symm.trans ((iffStep _ _).mp e).1)

theorem served (p : paid C hr x w s) (g : synced s) (k : Fin 2) :
    paid C hr x (w.append (packet k)) (doneAt k s) ∧ synced (doneAt k s) ∧
    (doneAt k s).1 = s.1 ∧
    patternOf (doneAt k s) = Pair339.both (patternOf s) ∧
    remaining C x (w.append (packet k)) = remaining C x (w.append (Flow342.give k)) := by
  obtain ⟨a,b⟩ := finish p g k
  obtain ⟨c,_,m,_⟩ := Flow342.receive p k
  have e : rings (doneAt k s) = rings (Flow342.reached k s) :=
    b.trans ((congrArg (fun y => (knock (readAt s 0),knock y)) g).trans m.symm)
  obtain ⟨y,_,z⟩ := Paid342.responds p k
  have q := Paid342.close p a (by rw [e];exact y.2.2.1.2.2 0) (by rw [e];exact y.2.2.1.2.2 1)
  have h := congrArg (fun u : Rings => (Cross342.bits u.1.2,Cross342.bits u.2.2)) e
  refine ⟨q,(congrArg Prod.fst b).trans (congrArg Prod.snd b).symm,a.2.2.1,?_,?_⟩
  · exact Eq.trans (show patternOf (doneAt k s) = patternOf (Flow342.reached k s) from h) z
  · exact (Held320.samePattern q y (a.2.2.1.trans c.2.2.1.symm) h).2.1

theorem midway (p : paid C hr x w s) (g : synced s) (k : Fin 2) :
    Persistence307.paid C hr x (w.append (stage k)) (half k s) ∧
    pendingBit (readAt (half k s) 0) = true ∧ pendingBit (readAt (half k s) 1) = false ∧
    (¬ held (readAt (half k s) 0)) ∧ (¬ held (readAt (half k s) 1)) ∧
    seen (readAt (half k s) 0) = seen (readAt s 0) ∧
    seen (readAt (half k s) 1) = seen (knock (readAt s 0)) := by
  obtain ⟨a,b⟩ := halfway p g k
  refine ⟨Base346.original p a,?_⟩
  rw [show readAt (half k s) 0 = _ from congrArg Prod.fst b,
    show readAt (half k s) 1 = _ from congrArg Prod.snd b]
  exact Split347.trace _ (p.2.2.1.2.2 0)

theorem noThird (p : paid C hr x w s) (g : synced s) (k : Fin 2) (n : ℕ) :
    ¬ ∃ t, Executes step (attempt k (n+3)) s t := by
  induction n with
  | zero =>
    rintro ⟨t,e⟩
    obtain ⟨u,a,b⟩ := (executes_append step (packet k) unitWord _ _).mp e
    have d := Prediction312.uniqueEnd (packet k) a (finish p g k).1.1
    subst u
    exact blocked _ ((served p g k).1.2.2.1.2.2 0) ⟨t,b⟩
  | succ n ih =>
    rintro ⟨t,e⟩
    rw [attempt] at e
    obtain ⟨u,a,_⟩ := (executes_append step _ _ _ _).mp e
    exact ih ⟨u,a⟩

theorem exactlyTwo (p : paid C hr x w s) (g : synced s) (k : Fin 2) (n : ℕ) :
    (∃ t, paid C hr x (w.append (attempt k n)) t) ↔ n = 2 := by
  constructor
  · rintro ⟨t,q⟩
    obtain ⟨u,a,b⟩ := (executes_append step _ _ _ _).mp q.1
    have h := Prediction312.uniqueEnd w a p.1
    subst u
    match n with
    | 0 =>
      have e := Prediction312.uniqueEnd (incoming k) b (Wire346.sampled p k).1.1
      subst t
      have z := (Parity346.parity p g k 0 0).mp (q.2.2.1.2.2 0)
      omega
    | 1 =>
      have e := Prediction312.uniqueEnd (stage k) b (halfway p g k).1.1
      subst t
      exact False.elim ((midway p g k).2.2.2.1 (q.2.2.1.2.2 0))
    | 2 => rfl
    | m+3 => exact False.elim (noThird p g k m ⟨t,b⟩)
  · rintro rfl
    exact ⟨_,(served p g k).1⟩

end Seeker.Paid347

namespace Seeker.Columns347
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

/-- A mismatch must still be present under all four initial phases,
    with the drive changed once and fixed from then on. -/
theorem liveColumns (i j : Role) :
    (∀ p : Phase, Wire342.pendingBit
      (!Interface149.input p,fun k => if k = 3 then eight p i else eight p j) = true) ↔
      pair i j := by
  fin_cases i <;> fin_cases j <;> decide

theorem twice (d : Bool) (i : Role) : turn d (turn d i) = opp i := by
  cases d <;> fin_cases i <;> rfl

theorem back (d : Bool) (i : Role) : turn d (turn (!d) i) = i := by
  cases d <;> fin_cases i <;> rfl

theorem different (i : Role) : opp i ≠ i := by fin_cases i <;> decide

theorem orbit (d : Bool) (i : Role) (h : active i) :
    i = 3 ∨ i = turn d 3 ∨ i = opp 3 ∨ i = turn d (opp 3) := by
  revert h
  cases d <;> fin_cases i <;> decide

theorem axis (d : Bool) (i : Role) (h : active i) :
    (i = 3 ∨ i = opp 3) ∨ (i = turn d 3 ∨ i = turn d (opp 3)) := by
  revert h
  cases d <;> fin_cases i <;> decide

/-- The columns at gates 3 and 7 are related through the final
    quarter. Include the misleading singleton pair (0,4) in the test. -/
theorem related (i j : Role) :
    (pair i (turn false i) ∧ pair j (turn false j)) ∨
    (pair i (turn false j) ∧ pair j (turn false i)) →
    ((i = 3 ∨ i = 2) ∧ j = i) ∨ (active i ∧ j = opp i) := by
  fin_cases i <;> fin_cases j <;> decide

theorem untwist (i : Role) : opp (opp i) = i := by fin_cases i <;> rfl

theorem halfTurn (i : Role) (d : Bool) :
    turn d (opp i) = opp (turn d i) := by
  cases d <;> fin_cases i <;> rfl

theorem other (d : Bool) (i : Role) (h : i = 3 ∨ i = 2) :
    ¬ (turn d i = 3 ∨ turn d i = 2) := by
  revert h
  cases d <;> fin_cases i <;> decide

end Seeker.Columns347

namespace Seeker.Twin347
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
open Native331 Swap344
open Return304 (push instruction oneWire runOne)
open APFMark.Inside (a_listed_cell_drawn_is_that_cell)
open Wire344 (index atGate)
open Wire342 (pendingBit)
open Columns347 (turn)
open Gate347 (release)
open Wire346 (incoming sample)

theorem legal (d : Bool) (s : Room) : runWith (send d) s (move d s) := by
  refine ⟨runOne _ _,?_,rfl,funext (a_listed_cell_drawn_is_that_cell twoModulators.dims s.2)⟩
  change keptFrag gTwo gTwo gTwo (oneWire (wire d)) ∪ ∅ ⊆ _
  rw [Finset.union_empty]
  exact Dispatch.wireCost _

theorem execute (p : paid C hr x w s) (k : Fin 2) (d : Bool) :
    runWith (packet d k) s (outcome d k s) := by
  have b : readAt (sample k s) 1 = Sense331.trigger (readAt s 1) :=
    congrArg Prod.snd (Flow342.receive p k).2.1
  refine glue (glue (Wire346.sampled p k).1 (Gate347.asks _ (Once346.starts p k) ?_)) (legal d _)
  rw [b]
  exact (Wire342.pending _ (p.2.2.1.2.2 1)).2

theorem pins (s : Room) (d : Bool) (i : Fin 2) :
    (readAt (move d (release s)) i).1 = (readAt s i).1 := by
  have a : value ((release s).2.2 0) = value (s.2.2 0) :=
    (congrArg value (Gate347.after _ 0 (by decide))).trans (Gate346.back s)
  have b : value ((release s).2.2 9) = value (s.2.2 9) :=
    (Gate347.back _).trans (congrArg value (Gate346.after _ 9 (by decide)))
  cases d <;> fin_cases i <;> first | exact a | exact b

theorem routing (d b : Bool) (i : Fin 8) :
    address d (index b i) = index (!b) (turn d i) := by
  cases d <;> cases b <;> fin_cases i <;> rfl

theorem fromGate (s : Room) (d : Bool) (j : Fin 18) :
    (move d s).2.2 j = s.2.2 (address d j) := by
  cases d <;> fin_cases j <;> rfl

theorem raw (s : Room) (d b : Bool) (i : Fin 8) :
    atGate (move d (release s)) b i = atGate s (!b) (turn d i) := by
  have a : atGate (move d (release s)) b i = atGate (release s) (!b) (turn d i) := by
    unfold atGate
    rw [fromGate,routing]
  refine a.trans ?_
  obtain ⟨m,n⟩ := Routes344.nonpin (!b) (turn d i)
  exact (Gate347.after _ _ n).trans (Gate346.after _ _ m)

theorem action (p : paid C hr x w s) (g : synced s) (d : Bool) (k i : Fin 2) :
    readAt (outcome d k s) i = answer d (readAt s 0) := by
  have e : readAt s i = readAt s 0 := by fin_cases i; rfl; exact g.symm
  refine Prod.ext ((pins _ _ _).trans (((Wire346.sampled p k).2.1 i).trans
    (congrArg (fun r : Raw => !r.1) e))) ?_
  have a (b : Bool) (j : Fin 8) : value (atGate (outcome d k s) b j) =
      (readAt s 0).2 (turn d j) := by
    rw [outcome,raw]
    obtain ⟨u,v⟩ := Routes344.nonpin (!b) (turn d j)
    refine (congrArg value ((Wire346.sampled p k).2.2 _ u v)).trans ?_
    cases b
    · have r := congrFun (congrArg Prod.snd g.symm) (turn d j)
      generalize turn d j = l at *
      fin_cases l <;> exact r
    · generalize turn d j = l at *
      fin_cases l <;> rfl
  funext j
  fin_cases i
  · have r := a false j
    fin_cases j <;> exact r
  · have r := a true j
    fin_cases j <;> exact r

theorem blocksSplit (p : paid C hr x w s) (g : synced s) (k : Fin 2) :
    ¬ ∃ z, Executes step Gate347.both (Split347.half k s) z := by
  rintro ⟨z,e⟩
  exact Bool.false_ne_true ((Paid347.midway p g k).2.2.1.symm.trans (Gate347.needs _ _ e).2)

end Seeker.Twin347

namespace Seeker.Pair347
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
open Columns347
variable {Q F G : Slot → Slot} {d : Bool}

theorem slots {x y : Slot} {i : Role} (a : x.2 = i) (b : y.2 = i) (h : x ≠ y) :
    (x = (false,i) ∧ y = (true,i)) ∨ (x = (true,i) ∧ y = (false,i)) := by
  rcases x with ⟨j,r⟩
  rcases y with ⟨l,s⟩
  change r = i at a
  change s = i at b
  subst r s
  cases j <;> cases l <;> first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩ | exact (h rfl).elim

theorem orient (j : Function.Injective Q) (z : lands Q d) (c : Function.Commute F Q) :
    ∃ L, Function.Injective L ∧ lands L false ∧ Function.Commute F L := by
  cases d
  · exact ⟨Q,j,z,c⟩
  · refine ⟨fun x => Q (Q (Q x)),j.comp (j.comp j),?_,?_⟩
    · intro x
      rw [z,z,z]
      rfl
    · intro x
      rw [c (Q (Q x)),c (Q x),c x]

theorem classify (j : Function.Injective Q) (z : lands Q d) (c : Function.Commute F Q)
    (a : live F) :
    (((F A).2 = 3 ∨ (F A).2 = 2) ∧ (F B).2 = (F A).2) ∨
    (active (F A).2 ∧ (F B).2 = opp (F A).2) := by
  obtain ⟨L,l,o,h⟩ := orient j z c
  have u : (L A).2 = 7 := o A
  have v : (L B).2 = 7 := o B
  have e (x : Slot) : (F (L x)).2 = R (F x).2 := by rw [h x,o]
  apply related
  rw [← show (F (L A)).2 = turn false (F A).2 from e A,
      ← show (F (L B)).2 = turn false (F B).2 from e B]
  rcases slots u v (l.ne (show A ≠ B by decide)) with ⟨r,t⟩|⟨r,t⟩
  · rw [r,t]; exact Or.inl ⟨a false,a true⟩
  · rw [r,t]; exact Or.inr ⟨a false,a true⟩

theorem pull (j : Function.Injective Q) (z : lands Q d) (c : Function.Commute F Q)
    (a : live F) {x y : Slot} (h : x ≠ y) (i : x.2 = 3) (l : y.2 = 3)
    (e : (F x).2 = (F y).2) : (F x).2 = 3 ∨ (F x).2 = 2 := by
  have m := classify j z c a
  have same : (F B).2 = (F A).2 := by
    rcases slots i l h with ⟨r,t⟩|⟨r,t⟩ <;> rw [r,t] at e
    · exact e.symm
    · exact e
  rcases m with ⟨n,_⟩|⟨_,n⟩
  · rcases slots i l h with ⟨r,_⟩|⟨r,_⟩ <;> rw [r]
    · exact n
    · exact (show (F B).2 = 3 ∨ (F B).2 = 2 by rw [same]; exact n)
  · exact (different _ (n.symm.trans same)).elim

/-- Any nonempty proper block and its complementary block must
    give opposite roles at the two copies of the first visible gate. -/
theorem antipodes (j : Function.Injective Q) (z : lands Q d)
    (c : Function.Commute F Q) (k : Function.Commute G Q)
    (a : live F) (b : live G) (e : ∀ x, G (F x) = Q x) :
    active (F A).2 ∧ (F B).2 = opp (F A).2 := by
  rcases classify j z c a with ⟨ha,hb⟩|ok
  · have ne : F A ≠ F B := fun h => (show A ≠ B by decide)
      (j ((e A).symm.trans ((congrArg G h).trans (e B))))
    have r (x : Slot) : (Q (Q x)).2 = opp x.2 := by rw [z,z,twice]
    have t (x : Slot) : (G (Q (Q (F x)))).2 = turn d (opp x.2) := by
      rw [k (Q (F x)),k (F x),e,z,r]
    rcases ha with u|u
    · have o := pull j z k b ne u (hb.trans u) (by rw [e,e,z,z])
      rw [e,z] at o
      exact (other d 3 (.inl rfl) o).elim
    · have o := pull j z k b (j.ne (j.ne ne)) (by rw [r,u]; rfl)
        (by rw [r,hb,u]; rfl) (by rw [t,t])
      rw [t] at o
      exact (other d 2 (.inr rfl) o).elim
  · exact ok

end Seeker.Pair347

namespace Seeker.Square347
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
open Columns347 Pair347
variable {Q F : Slot → Slot} {d : Bool}

theorem rotate (h : lands Q d) (n : ℕ) (x : Slot) :
    (Q^[n] x).2 = (turn d)^[n] x.2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',h,ih,Function.iterate_succ_apply']

theorem span (d : Bool) (i : Role) (h : active i) :
    ∃ n : Fin 4, (turn d)^[n.val] 3 = i := by
  revert h
  cases d <;> fin_cases i <;> decide

theorem evenStep (d : Bool) (n : Fin 4) :
    let a := (turn d)^[n.val] 3
    (turn d)^[n.val] a ≠ turn d 3 ∧ (turn d)^[n.val] (opp a) ≠ turn d 3 := by
  cases d <;> fin_cases n <;> decide

theorem carries (c : Function.Commute F Q) (h : lands Q d) (n : ℕ) (x : Slot) :
    (F (Q^[n] x)).2 = (turn d)^[n] (F x).2 := by
  rw [c.iterate_right n x,rotate h]

/-- The two copies of role 3 read opposite roles after one partial
    step. Follow them around the quarter to cover the whole visible layer. -/
theorem images (j : Function.Injective Q) (h : lands Q d) (c : Function.Commute F Q)
    (z : (F B).2 = opp (F A).2) {x y : Slot} (hy : active x.2) (e : x.2 = y.2)
    (ne : x ≠ y) : (F x).2 ≠ (F y).2 := by
  obtain ⟨n,k⟩ := span d _ hy
  have v : Q^[n.val] A ≠ Q^[n.val] B := (j.iterate n.val).ne (by decide)
  have a : (Q^[n.val] A).2 = x.2 := (rotate h _ _).trans k
  have b : (Q^[n.val] B).2 = x.2 := (rotate h _ _).trans k
  have sep : (F (Q^[n.val] A)).2 ≠ (F (Q^[n.val] B)).2 := by
    rw [carries c h,carries c h,z]
    exact ((show Function.Injective (turn d) from
      (show Function.LeftInverse (turn (!d)) (turn d) by
        intro i; cases d <;> fin_cases i <;> rfl).injective).iterate n.val).ne
          (Columns347.different _).symm
  obtain ⟨l,i⟩ := x
  obtain ⟨r,m⟩ := y
  change i = m at e
  subst m
  rcases slots a b v with ⟨u,t⟩ | ⟨u,t⟩ <;> rw [u,t] at sep <;>
    cases l <;> cases r <;> first | exact (ne rfl).elim | exact sep | exact sep.symm

theorem square (inj : Function.Injective F) (j : Function.Injective Q) (h : lands Q d) (c : Function.Commute F Q)
    (a : active (F A).2) (z : (F B).2 = opp (F A).2) :
    (F (F A)).2 ≠ turn d 3 ∧ (F (F B)).2 ≠ opp (F (F A)).2 := by
  obtain ⟨n,k⟩ := span d _ a
  constructor
  · have v : Q^[n.val] A ≠ Q^[n.val] B := (j.iterate n.val).ne (by decide)
    have u : (Q^[n.val] A).2 = (F A).2 := (rotate h _ _).trans k
    have t : (Q^[n.val] B).2 = (F A).2 := (rotate h _ _).trans k
    have r := evenStep d n
    change (turn d)^[n.val] ((turn d)^[n.val] 3) ≠ turn d 3 ∧
      (turn d)^[n.val] (opp ((turn d)^[n.val] 3)) ≠ turn d 3 at r
    rw [k,← z,← carries c h,← carries c h] at r
    have choose : F A = Q^[n.val] A ∨ F A = Q^[n.val] B := by
      have e : F A = ((F A).1,(F A).2) := rfl
      rcases slots u t v with ⟨i,l⟩|⟨i,l⟩ <;> rw [i,l] <;>
        cases h1 : (F A).1 <;> rw [h1] at e <;> first | exact Or.inl e | exact Or.inr e
    intro o
    rcases choose with p|p
    · exact r.1 ((congrArg (fun z => (F z).2) p.symm).trans o)
    · exact r.2 ((congrArg (fun z => (F z).2) p.symm).trans o)
  · have r (x : Slot) : (Q (Q x)).2 = opp x.2 := by rw [h,h,twice]
    have v : Q (Q (F A)) ≠ F B := by
      intro e
      have u : Q (Q A) ≠ B := fun p => Columns347.different 3 ((r A).symm.trans (congrArg Prod.snd p))
      apply u
      exact inj (by rw [c (Q A),c A,e])
    have aa : active (Q (Q (F A))).2 := by
      rw [r]
      exact (show ∀ i, active i → active (opp i) by decide) _ a
    have m := images j h c z aa ((r _).trans z.symm) v
    rw [c _,c _,r] at m
    exact m.symm

end Seeker.Square347

namespace Seeker.Clock347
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
open Columns347 Pair347
open Interface149 (Phase eight input)
open Wire342 (pendingBit)
variable {P : Slot → Slot} {n : ℕ} {d : Bool}

theorem calibrated (e : endpoint P n d) : lands (P^[n]) d := by
  rintro ⟨b,i⟩
  exact Orbit344.separate _ _ (e b i)

theorem guards (h : bothLive P n) (m : ℕ) (v : m < n) : live (P^[m]) := by
  intro b
  apply (liveColumns _ _).mp
  exact h m v b

theorem commute (P : Slot → Slot) (m n : ℕ) : Function.Commute (P^[m]) (P^[n]) := by
  intro x
  rw [← Function.iterate_add_apply,← Function.iterate_add_apply,Nat.add_comm m n]

theorem proper (j : Function.Injective P) (e : endpoint P n d)
    (h : bothLive P n) (m : ℕ) (u : 0 < m) (v : m < n) :
    active (P^[m] A).2 ∧ (P^[m] B).2 = opp (P^[m] A).2 := by
  refine antipodes (j.iterate n) (calibrated e) (commute P m n) (commute P (n-m) n)
    (guards h m v) (guards h (n-m) (by omega)) ?_
  intro x
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel (le_of_lt v)]

/-- Uniform duration is a parameter, not fixed in advance to one.
    No order bound on the permutation and no limit on n are assumed. -/
theorem unique (j : Function.Injective P) (e : endpoint P n d) (h : bothLive P n) :
    n = 1 := by
  have z := calibrated e
  have pos : n ≠ 0 := by
    intro r
    subst n
    have y : (3 : Role) = turn d 3 := z A
    cases d <;> revert y <;> decide
  by_contra b
  obtain ⟨u,v⟩ := proper j e h 1 (by decide) (by omega)
  obtain ⟨x,y⟩ := Square347.square (F := P) j (j.iterate n) z (commute P 1 n) u v
  by_cases r : n = 2
  · subst n
    exact x (z A)
  · exact y (proper j e h 2 (by decide) (by omega)).2

theorem eitherWay (d : Bool) :
    Function.Bijective (across d) ∧ bothLive (across d) 1 ∧
    endpoint (across d) 1 d ∧ ¬ endpoint (across d) 1 (!d) := by
  have undo (a : Bool) : Function.LeftInverse (across (!a)) (across a) := by
    rintro ⟨b,i⟩
    cases a <;> cases b <;> fin_cases i <;> rfl
  refine ⟨⟨(undo d).injective,?_⟩,?_,fun _ _ _ => rfl,?_⟩
  · have v := (undo (!d)).surjective
    rw [Bool.not_not] at v
    exact v
  · intro m t b p
    have : m = 0 := by omega
    subst m
    exact (Wire342.pending (Pulse330.ring p) (Interface149.eightHeld p)).2
  · intro r
    have h : turn d 3 = turn (!d) 3 := calibrated r A
    cases d <;> revert h <;> decide

end Seeker.Clock347

namespace Seeker.Both347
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
open Native331 Swap344 Twin347
open Pair339 (both)

theorem state (d : Bool) (r : Raw) (h : held r) :
    held (answer d r) ∧ seen (answer d r) = spin^[distance d] (seen r) := by
  obtain ⟨i,rfl⟩ := Motion330.state _ h
  unfold held
  cases d <;> fin_cases i <;> decide

theorem served (p : paid C hr x w s) (g : synced s) (k : Fin 2) (d : Bool) :
    paid C hr x (w.append (packet d k)) (outcome d k s) ∧ synced (outcome d k s) ∧
    patternOf (outcome d k s) = both^[distance d] (patternOf s) ∧
    remaining C x (w.append (packet d k)) = remaining C x (History344.path w (distance d)) ∧
    ¬ ∃ t, Executes step Gate347.both (outcome d k s) t := by
  have run := Twin347.execute p k d
  have f := action p g d k
  obtain ⟨h,m⟩ := state d (readAt s 0) (p.2.2.1.2.2 0)
  have u (i : Fin 2) : held (readAt (outcome d k s) i) := by rw [f]; exact h
  have q := Paid342.close p run (u 0) (u 1)
  have v (i : Fin 2) : signAt (outcome d k s) i = spin^[distance d] (signAt s i) := by
    have a : readAt s 0 = readAt s i := by fin_cases i; rfl; exact g
    exact (congrArg Motion330.seen (f i)).trans (m.trans (congrArg (spin^[distance d] ∘ Motion330.seen) a))
  have y : patternOf (outcome d k s) = both^[distance d] (patternOf s) := by
    cases d <;> exact Prod.ext (v 0) (v 1)
  obtain ⟨a,_,b,c⟩ := History344.series p g (distance d)
  refine ⟨q,(f 0).trans (f 1).symm,y,
    (Held320.samePattern q a (run.2.2.1.trans b.symm) (y.trans c.symm)).2.1,?_⟩
  rintro ⟨t,e⟩
  exact Bool.false_ne_true ((Wire342.pending _ (u 0)).1.symm.trans (Gate347.needs _ _ e).1)

/-- Both native checks can pass for either permutation. Their settled
    paid answers disagree. The reversed wire fails the one-drive test. -/
theorem alternatives (p : paid C hr x w s) (g : synced s) (k : Fin 2) :
    remaining C x (w.append (packet true k)) = remaining C x (w.append (Flow342.give k)) ∧
    remaining C x (w.append (packet false k)) ≠ remaining C x (w.append (packet true k)) ∧
    ¬ Cross342.via (signAt s 0) (signAt (outcome false k s) 0) := by
  obtain ⟨a,_,f,v,_⟩ := served p g k true
  obtain ⟨b,_,m,_,_⟩ := served p g k false
  have h : signAt (outcome false k s) 0 = spin (spin (spin (signAt s 0))) :=
    congrArg Prod.fst m
  refine ⟨v.trans ((Swap344.hop p g).2.2.2.2 k),?_,?_⟩
  · intro e
    have u := m.symm.trans ((Held320.recoverPattern b a e).trans f)
    exact (Cross342.opposite (spin (signAt s 0))).2.1 (congrArg Prod.fst u)
  · rw [h]
    exact fun t => (Cross342.opposite _).1 (Cross342.forward t)

end Seeker.Both347

namespace Seeker.Events347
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
open Swap344 Wire347 Split347 Paid347
open Train342 (pin)

theorem events (p : paid C hr x w s) (g : synced s) (ls : List Bool) :
    paid C hr x (word w ls) (room s ls) ∧ synced (room s ls) ∧
    (room s ls).1 = s.1 ∧
    patternOf (room s ls) = Pair339.both^[ls.length] (patternOf s) := by
  induction ls using List.reverseRecOn with
  | nil => exact ⟨p,g,rfl,rfl⟩
  | append_singleton ls i ih =>
    obtain ⟨a,b,c,d⟩ := ih
    obtain ⟨q,h,u,v,_⟩ := served a b (pin i)
    unfold word room
    rw [List.foldl_append,List.foldl_append,List.length_append,List.length_singleton,
      Function.iterate_succ_apply']
    exact ⟨q,h,u.trans c,v.trans (congrArg Pair339.both d)⟩

theorem agrees (p : paid C hr x w s) (g : synced s) (ls : List Bool) :
    remaining C x (word w ls) = remaining C x (Events346.word w ls) := by
  obtain ⟨a,_,c,d⟩ := events p g ls
  obtain ⟨u,_,v,z⟩ := Events346.events p g ls
  exact (Held320.samePattern a u (c.trans v.symm) (d.trans z.symm)).2.1

theorem test (s z : Room) :
    Executes step probe s z ↔ (signAt s 0).1 = true ∧ z = s := by
  unfold probe
  rw [Cells151.readIff]
  rfl

/-- One exchange makes a physical difference on the original
    three-key trial even though all settled paid futures agree. -/
theorem separates (p : paid C hr x w s) (l : signAt s 0 = base) (g : synced s) (k : Fin 2) :
    paid C hr x ((w.append (Once346.packet k)).append probe) (Once346.result k s) ∧
    ¬ remaining C x (w.append (stage k)) ⟨gTwo,probe⟩ := by
  obtain ⟨_,q,_,z,_⟩ := Once346.once p g k
  obtain ⟨a,_,b⟩ := Paid342.responds p k
  have e := (Held320.recoverPattern q a z).trans b
  have u : signAt (Once346.result k s) 0 = spin (signAt s 0) := congrArg Prod.fst e
  obtain ⟨m,_,_,_,_,v,_⟩ := midway p g k
  have h : signAt (half k s) 0 = signAt s 0 := v
  refine ⟨appendPaid q _ ((test _ _).mpr ⟨?_,rfl⟩) q.2.2.1 (Cells151.cost (.inr 4)),?_⟩
  · rw [u,l]; rfl
  · intro r
    obtain ⟨⟨y,d⟩,_⟩ := (m.2.2.2.2.2 probe).mp r
    have f := ((test _ _).mp d).1
    rw [h,l] at f
    exact Bool.false_ne_true f

end Seeker.Events347

namespace Seeker.Result347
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
open Swap344
open Twin347 (outcome)
open Events347 (room word)

theorem driveIff (p : paid C hr x w s) (g : synced s) (k : Fin 2) (d : Bool) :
    Cross342.via (signAt s 0) (signAt (outcome d k s) 0) ↔ d = true := by
  constructor
  · intro e
    cases d
    · exact False.elim ((Both347.alternatives p g k).2.2 e)
    · rfl
  · rintro rfl
    have h := p.2.2.1.2.2 0
    have u : signAt (outcome true k s) 0 = spin (signAt s 0) :=
      congrArg Prod.fst (Both347.served p g k true).2.2.1
    have y : Cross342.fired (readAt s 0) (Paid342.levelsAt s k 0) 2 = 1 :=
      Paid342.exactlyOne p k 0
    exact ⟨readAt s 0,Paid342.levelsAt s k 0,2,4,h,rfl,le_rfl,le_of_eq y,
      (Cross342.one _ h _ 2 4 le_rfl y).trans u.symm⟩

theorem proveTrial (p : paid C hr x w s) (l : signAt s 0 = base) (r : signAt s 1 = base) :
    trial C hr x w s := by
  have g := aligned p (l.trans r.symm)
  refine ⟨g,Events347.separates p l g,?_⟩
  intro ls v u
  obtain ⟨q,h,_⟩ := Events347.events p g ls
  refine ⟨q,h,Events347.agrees p g ls,?_⟩
  intro k
  obtain ⟨a,_,_,b,c,_⟩ := Paid347.midway q h k
  exact ⟨a,b,c,Twin347.blocksSplit q h k,Paid347.exactlyTwo q h k,
    Max346.onlyOne q h k,(Both347.alternatives q h k).2.1,
    fun d => ⟨(Both347.served q h k d).1,driveIff q h k d⟩⟩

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
      trial C hr x w s := by
  intro hr x
  obtain ⟨a,d,g,t,wr,cl,keep,task,initial,extra,s,p,e,l,r,_⟩ := Certain316.named C hc b
  exact ⟨a,d,g,t,wr,cl,keep,task,initial,extra,s,p,e,l,r,proveTrial p l r⟩

end Seeker.Result347
