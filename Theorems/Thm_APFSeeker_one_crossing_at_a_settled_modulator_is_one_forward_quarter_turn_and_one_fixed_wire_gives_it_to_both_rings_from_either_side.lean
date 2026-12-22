/-
name: APFSeeker_one_crossing_at_a_settled_modulator_is_one_forward_quarter_turn_and_one_fixed_wire_gives_it_to_both_rings_from_either_side
title: One crossing at a settled modulator is one forward quarter turn, and one fixed wire gives it to both rings from either side
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 342 of the packet 350 to 353 (251 sources), Closet seeker/342/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 1. At a settled modulator one change of the held input is one forward quarter turn, by the installed theorem of the modulator. A backward quarter
    needs three changes.
 2. One fixed wire compares each ring's drive with its two old outputs and passes a waiting change to the other drive. It leaves all sixteen gate values
    alone. After either ring's own knock both rings take one forward quarter, on the original trial at three keys.
 3. For every finite list of arrivals, taken one at a time, both signs count the arrivals by fours. Two lists have the same whole paid
    future just when the two counts have the same sum by fours.
 4. Without the wire the two rings keep all sixteen settings. Two changes before one sample undo each other.
 5. On four steps round, going forward or staying, one stay makes all four stay.
 6. The answer so given is Paper 6's fold on each of four blocks. A joint run on four blocks at once is not claimed.
 Sources, in order: Cross342, Native342, Wire342, Flow342, Paid342, Train342, Test342, Rigidity342, Signal342, Law342, Fit342, Control342,
    Other342, Result342, Block342.
note: Said of the original two-ring occupant and its alignment (actualJointTwo, alignTwo), or of the finite inputs named. Rows 4020 and 4021 have what that occupant does not meet; so these stand as calculations on it. That the counted joint must do such a test is not claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S342_TheContactThatPassesAWaitingChangeToTheOtherDrive
import Theorems.Thm_APFSeeker_the_receiver_that_closes_on_two_turns_and_shows_the_opposite_sign_after_one_of_each_has_one_next_step_for_either_member
import Theorems.Thm_APFSeeker_a_receiver_that_reads_only_the_present_source_and_ever_tells_a_knock_from_idle_already_differs_at_the_first_visible_change
import Theorems.Thm_APFSeeker_two_fixed_links_that_sample_the_source_start_the_other_ring_at_the_second_or_at_the_fourth_update_with_the_same_settled_futures_part_1
import Theorems.Thm_APFSeeker_six_return_checks_leave_one_additive_reading_of_two_held_rings_and_it_is_the_product_on_one_original_word_that_meets_all_sixteen_pairs
import Theorems.Thm_APFSeeker_the_first_change_a_ring_shows_is_forward_and_a_joint_whose_first_settled_answer_is_backward_has_already_shown_the_forward_one_part_1
import Theorems.Thm_APFSeeker_a_receiver_that_keeps_all_eight_raw_joints_passes_the_full_service_and_every_renewal_and_the_old_copy_keeps_at_most_four_of_them
import Theorems.Thm_APFSeeker_for_two_rings_loaded_before_delivery_one_ordinary_step_of_the_resting_answer_that_is_again_an_answer_gives_the_product_classes
import Definitions.Def_APFSeeker_S340_TwoCommandsWithoutAResetAndTheSignsTheyReturn
import Theorems.Thm_APFSeeker_which_of_four_fixed_references_cancels_the_held_pair_fixes_the_shared_turn_for_a_receiver_that_answers_by_one_held_pair
import Theorems.Thm_APFSeeker_one_returned_answer_that_drives_the_same_ring_round_through_either_place_needs_the_shared_turn_and_the_plain_contact_fails_the_second_place
import Definitions.Def_APFSeeker_S328_ThePlainPanelTheKeptBitAndTheGateThatClosesOnIt
import Definitions.Def_APFSeeker_S319_TheWiresThatWriteTheProductOrTheConjugateBeforeTheCopyAndTheRenewedService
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
namespace Seeker.Axes335
end Seeker.Axes335
namespace Seeker.Clock341
end Seeker.Clock341
namespace Seeker.Contact326
end Seeker.Contact326
namespace Seeker.Control342
end Seeker.Control342
namespace Seeker.Cross342
end Seeker.Cross342
namespace Seeker.Cut339
end Seeker.Cut339
namespace Seeker.Cycle326
end Seeker.Cycle326
namespace Seeker.Cycle331
end Seeker.Cycle331
namespace Seeker.Drive330
end Seeker.Drive330
namespace Seeker.Flag321
end Seeker.Flag321
namespace Seeker.Flow342
end Seeker.Flow342
namespace Seeker.Moments340
end Seeker.Moments340
namespace Seeker.Motion330
end Seeker.Motion330
namespace Seeker.Moves339
end Seeker.Moves339
namespace Seeker.Native331
end Seeker.Native331
namespace Seeker.Native342
end Seeker.Native342
namespace Seeker.Pair339
end Seeker.Pair339
namespace Seeker.Port331
end Seeker.Port331
namespace Seeker.Pulse330
end Seeker.Pulse330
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
namespace Seeker.Sense331
end Seeker.Sense331
namespace Seeker.Signal342
end Seeker.Signal342
namespace Seeker.Six335
end Seeker.Six335
namespace Seeker.Spread340
end Seeker.Spread340
namespace Seeker.Sum328
end Seeker.Sum328
namespace Seeker.Test342
end Seeker.Test342
namespace Seeker.Trace341
end Seeker.Trace341
namespace Seeker.Train342
end Seeker.Train342
namespace Seeker.Whole335
end Seeker.Whole335
namespace Seeker.Wire342
end Seeker.Wire342

namespace Seeker.Cross342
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

/-- Direct invocation of the installed K1 modulator theorem. -/
theorem count (r : State) (s : held r) (a : ℕ → Bool) (k h : ℕ) (hh : 4 ≤ h) :
    result r a k h = spin^[fired r a k] (bits r.2) := by
  have map (n : ℕ) : bits ((quarterOn (3 : Fin 8) 7)^[n] r.2) =
      spin^[n] (bits r.2) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
      generalize ((quarterOn (3 : Fin 8) 7)^[n] r.2) = z
      obtain ⟨i,j,_⟩ := quarterOn_apply (3 : Fin 8) 7 (by decide) z
      exact Prod.ext i j
  obtain ⟨i,j⟩ := the_two_outputs_have_turned_a_quarter_for_each_crossing_of_the_input
    h hh r.1 a r.2 s k
  exact (Prod.ext i j).trans (map _)

/-- One actual change, however long the idle stretches. -/
theorem one (r : State) (s : held r) (a : ℕ → Bool) (k h : ℕ) (hh : 4 ≤ h)
    (e : fired r a k = 1) : result r a k h = spin (bits r.2) := by
  rw [count r s a k h hh,e]
  rfl

theorem forward {z u : Signs} (t : via z u) : adjacent z u := by
  obtain ⟨r,a,k,h,s,rfl,hh,le,rfl⟩ := t
  rw [count r s a k h hh]
  rcases (show fired r a k = 0 ∨ fired r a k = 1 from by omega) with e|e
  · rw [e]; exact Or.inl rfl
  · rw [e]; exact Or.inr rfl

theorem opposite (z : Signs) : ¬adjacent z (spin (spin (spin z))) ∧
    spin (spin z) ≠ z ∧ spin z ≠ z := by
  unfold adjacent
  rcases z with ⟨i,j⟩
  cases i <;> cases j <;> decide

/-- Even allowing two changes cannot implement the backward quarter. -/
theorem reverseNeedsThree (r : State) (s : held r) (a : ℕ → Bool) (k h : ℕ) (hh : 4 ≤ h)
    (e : result r a k h = spin (spin (spin (bits r.2)))) : 3 ≤ fired r a k := by
  rw [count r s a k h hh] at e
  by_contra! lt
  generalize fired r a k = n at e lt
  interval_cases n
  · exact (opposite _).1 (Or.inl e.symm)
  · exact (opposite _).1 (Or.inr e.symm)
  · exact (opposite (spin (spin (bits r.2)))).2.2 e.symm

end Seeker.Cross342

namespace Seeker.Native342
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
open Cross342
open SideAndRing (knock)

theorem atInput (s : Room) (k : Fin 2) :
    cell (after k s) k = knock (cell s k) := by
  change context89 (afterMem k s.2) k = _
  rw [contextAction]
  fin_cases k <;> rfl

theorem old (s : Room) (k : Fin 2) (n : ℕ) :
    heldBefore (cell s k).1 (inputAt s k) n = (cell ((after k)^[n] s) k).1 := by
  cases n <;> rfl

theorem flips (s : Room) (k : Fin 2) (n : ℕ) :
    inputAt s k n = !heldBefore (cell s k).1 (inputAt s k) n := by
  rw [old]
  unfold inputAt
  rw [Function.iterate_succ_apply',atInput]
  rfl

theorem number (s : Room) (k : Fin 2) (n : ℕ) :
    fired (cell s k) (inputAt s k) n = n := by
  unfold Cross342.fired
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [crossings,ih]
    have neq : inputAt s k n ≠ heldBefore (cell s k).1 (inputAt s k) n := by
      rw [flips s k n]
      cases heldBefore (cell s k).1 (inputAt s k) n <;> decide
    rw [if_neg neq]

/-- Actual eight gate values, including all six other gates, not a fit
    of the terminal two signs to a drive chosen after the fact. -/
theorem gates (s : Room) (k : Fin 2) (n : ℕ) :
    drivenTrace eightStep 4 (inputAt s k) (cell s k).2 n =
      (cell ((after k)^[n] s) k).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [drivenTrace,ih,flips,old,Function.iterate_succ_apply',atInput]
    rfl

theorem reads (s : Room) (k : Fin 2) (n : ℕ) :
    result (cell s k) (inputAt s k) n 4 = signAt ((after k)^[n] s) k := by
  unfold Cross342.result
  rw [gates]
  rfl

theorem hit (p : paid C hr x w s) (k : Fin 2) :
    paid C hr x (w.append (nativeWord k)) (after k s) ∧
    fired (cell s k) (inputAt s k) 1 = 1 ∧
    via (signAt s k) (signAt (after k s) k) ∧
    signAt (after k s) k = spin (signAt s k) := by
  have h : held (cell s k) := p.2.2.1.2.2 k
  refine ⟨turnPaid p k,number s k 1,⟨cell s k,inputAt s k,1,4,h,rfl,le_rfl,
    le_of_eq (number s k 1),reads s k 1⟩,?_⟩
  exact (reads s k 1).symm.trans (Cross342.one _ h _ 1 4 le_rfl (number s k 1))

end Seeker.Native342

namespace Seeker.Wire342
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
open Native331 Port331
open Return304 (push instruction oneWire runOne)
open APFMark.Inside (a_listed_cell_drawn_is_that_cell)
open Fiber220 (toggle)
open Sense331 (trigger)
open Motion330 (Raw)
open Cycle331 (Rings)

theorem executes (s : Room) : runWith send s (put s) := by
  refine ⟨runOne _ _,?_,rfl,funext (a_listed_cell_drawn_is_that_cell twoModulators.dims s.2)⟩
  change keptFrag gTwo gTwo gTwo (oneWire contact) ∪ ∅ ⊆ _
  rw [Finset.union_empty]
  exact Dispatch.wireCost _

theorem relayBit (b : Bool) (r : Raw) : (b != r.1) = (relay b r).1 := by
  rcases r with ⟨a,z⟩
  cases b <;> cases a <;> rfl

theorem relayGates (b : Bool) (r : Raw) : (relay b r).2 = r.2 := by
  cases b <;> rfl

theorem action (s : Room) : rings (put s) = route (rings s) := by
  apply Prod.ext
  · apply Prod.ext
    · change readE s (toggle (request 11 15 19) (.var 2)) =
        (relay (pendingBit (rings s).2) (rings s).1).1
      rw [← relayBit]
      simp only [request,flipBit,inv]
      rfl
    · change (rings (put s)).1.2 = (relay (pendingBit (rings s).2) (rings s).1).2
      rw [relayGates]
      funext i
      fin_cases i <;> rfl
  · apply Prod.ext
    · change readE s (toggle (request 2 6 10) (.var 11)) =
        (relay (pendingBit (rings s).1) (rings s).2).1
      rw [← relayBit]
      simp only [request,flipBit,inv]
      rfl
    · change (rings (put s)).2.2 = (relay (pendingBit (rings s).1) (rings s).2).2
      rw [relayGates]
      funext i
      fin_cases i <;> rfl

theorem pending (r : Raw) (h : held r) :
    pendingBit r = false ∧ pendingBit (trigger r) = true := by
  obtain ⟨p,rfl⟩ := Motion330.state r h
  fin_cases p <;> exact ⟨rfl,rfl⟩

theorem joins (u : Rings) (h : held u.1) (g : held u.2) (k : Fin 2) :
    route u = u ∧ route (offer k u) = bothInputs u := by
  obtain ⟨l,l'⟩ := pending _ h
  obtain ⟨r,r'⟩ := pending _ g
  constructor
  · rw [route,l,r]; rfl
  · by_cases e : k = 0
    · rw [offer,if_pos e]
      change (relay (pendingBit u.2) (trigger u.1),relay (pendingBit (trigger u.1)) u.2) = _
      rw [r,l']
      rfl
    · rw [offer,if_neg e]
      change (relay (pendingBit (trigger u.2)) u.1,relay (pendingBit u.1) (trigger u.2)) = _
      rw [r',l]
      rfl

end Seeker.Wire342

namespace Seeker.Flow342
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
open Native331 Drive330 Wire342
open Sense331 (trigger)
open Split150 (feedback feedbackReading)
open APFMark.Wired
open SideAndRing (knock)

theorem input (k : Fin 2) (s : Room) :
    runWith (arrival k) s (atPin k s) ∧ rings (atPin k s) = Wire342.offer k (rings s) := by
  have g : (atPin k s).2.1 = s.2.1 := by funext i; fin_cases k <;> fin_cases i <;> rfl
  refine ⟨⟨⟨_,⟨trivial,rfl⟩,rfl⟩,?_,rfl,g⟩,?_⟩
  · change keptFrag gTwo gTwo gTwo (feedback k) ∪ ∅ ⊆ _
    rw [Finset.union_empty]
    exact Dispatch.wireCost _
  · fin_cases k
    · refine Prod.ext (feedbackReading 0 s) ?_
      exact congrArg readsCell (the_first_feed_back_runs_the_first_part_and_leaves_the_second s.2).2
    · refine Prod.ext ?_ (feedbackReading 1 s)
      exact congrArg readsCell (the_second_feed_back_runs_the_second_part_and_leaves_the_first s.2).2

theorem settleBoth (s : Room) :
    runWith finishWord s (finishAt s) ∧
    rings (finishAt s) = (Motion330.move (rings s).1 wait4,Motion330.move (rings s).2 wait4) := by
  obtain ⟨i,j,a,b,k⟩ := actual 0 s wait4
  obtain ⟨m,n,c,d,l⟩ := actual 1 (arrive 0 s wait4) wait4
  refine ⟨glue ⟨i,j,a,b⟩ ⟨m,n,c,d⟩,Prod.ext ?_ ?_⟩
  · exact (l 0 (by decide)).trans (Visible330.circuit _ _ _)
  · exact (Visible330.circuit _ _ _).trans (congrArg (fun u => Motion330.move u wait4) (k 1 (by decide)))

theorem run (s : Room) : runWith reply s (actOn s) ∧
    rings (actOn s) =
      (Motion330.move (Wire342.route (rings s)).1 wait4,Motion330.move (Wire342.route (rings s)).2 wait4) := by
  obtain ⟨a,b⟩ := settleBoth (put s)
  rw [Wire342.action] at b
  exact ⟨glue (Wire342.executes s) a,b⟩

theorem rest (u : Motion330.Raw) (h : held u) : Motion330.move u wait4 = u := by
  have e : Motion330.go u false = u := Prod.ext rfl h
  simp only [wait4,Motion330.move,e]

theorem receive (p : paid C hr x w s) (k : Fin 2) :
    runWith (give k) s (reached k s) ∧
    rings (put (atPin k s)) = bothInputs (rings s) ∧
    rings (reached k s) = (knock (rings s).1,knock (rings s).2) ∧
    rings (actOn s) = rings s := by
  have i : held (rings s).1 := p.2.2.1.2.2 0
  have j : held (rings s).2 := p.2.2.1.2.2 1
  obtain ⟨a,b⟩ := input k s
  obtain ⟨u,v⟩ := joins (rings s) i j k
  obtain ⟨m,n⟩ := run (atPin k s)
  have l := (run s).2
  rw [b,v] at n
  rw [u,rest _ i,rest _ j] at l
  exact ⟨glue a m,(Wire342.action _).trans ((congrArg Wire342.route b).trans v),n,l⟩

end Seeker.Flow342

namespace Seeker.Paid342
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
open Flow342 Native331
open SideAndRing (knock)

/-- A complete executed extension, with the original G2 union and
    both conditions on all future suffixes. -/
theorem close {u : Offer} (p : paid C hr x w s) (r : runWith u s t)
    (g : held (rings t).1) (h : held (rings t).2) :
    paid C hr x (w.append u) t := by
  obtain ⟨a,b,k,c⟩ := r
  have d : drawn t :=
    fun j => (congrArg value (congrFun c j)).trans (p.2.2.1.2.1 j)
  have e : t = (s.1,t.2) := Prod.ext k rfl
  have y : Persistence307.paid C hr x (w.append u) t := by
    rw [e] at a ⊢
    exact Meet317.attach (Meet317.weaken p) _ _ a d b
  exact ⟨y.1,y.2.1,⟨y.2.2.1,d,by intro j; fin_cases j; exact g; exact h⟩,y.2.2.2⟩

theorem still (p : paid C hr x w s) :
    paid C hr x (w.append reply) (actOn s) ∧
    remaining C x (w.append reply) = remaining C x w := by
  have r := (Flow342.run s).1
  have e := (receive p 0).2.2.2
  have a := close p r (by rw [e];exact p.2.2.1.2.2 0) (by rw [e];exact p.2.2.1.2.2 1)
  have eq : patternOf (actOn s) = patternOf s :=
    congrArg (fun z : Cycle331.Rings => (Cross342.bits z.1.2,Cross342.bits z.2.2)) e
  exact ⟨a,(Held320.samePattern a p r.2.2.1 eq).2.1⟩

theorem responds (p : paid C hr x w s) (k : Fin 2) :
    paid C hr x (w.append (give k)) (reached k s) ∧
    (reached k s).1 = s.1 ∧ patternOf (reached k s) = Pair339.both (patternOf s) := by
  obtain ⟨r,_,e,_⟩ := receive p k
  have j (i : Fin 2) : held (knock (context89 s.2 i)) ∧
      Cross342.bits (knock (context89 s.2 i)).2 = spin (signAt s i) := by
    have h := Native342.hit p i
    have m : held (Native342.cell (after i s) i) := h.1.2.2.1.2.2 i
    have n : Cross342.bits (Native342.cell (after i s) i).2 = spin (signAt s i) := h.2.2.2
    rw [Native342.atInput] at m n
    exact ⟨m,n⟩
  refine ⟨close p r (by rw [e];exact (j 0).1) (by rw [e];exact (j 1).1),r.2.2.1,?_⟩
  exact (congrArg (fun z : Cycle331.Rings => (Cross342.bits z.1.2,Cross342.bits z.2.2)) e).trans
    (Prod.ext (j 0).2 (j 1).2)

theorem exactlyOne (p : paid C hr x w s) (k i : Fin 2) :
    crossings (context89 s.2 i).1 (levelsAt s k i) 2 = 1 := by
  have e : (context89 (Wire342.put (atPin k s)).2 i).1 = !(context89 s.2 i).1 := by
    have u := (receive p k).2.1
    fin_cases i
    · exact congrArg (fun z : Cycle331.Rings => z.1.1) u
    · exact congrArg (fun z : Cycle331.Rings => z.2.1) u
  have calc2 (a b : Bool) : crossings a (fun n => if n = 0 then b else !a) 2 = 1 := by
    cases a <;> cases b <;> decide
  unfold levelsAt
  rw [e]
  exact calc2 _ _

end Seeker.Paid342

namespace Seeker.Train342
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
open Trace341 (visited)
open Flow342 (give)
open Cut339

theorem execute (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (ls : List Bool) :
    paid C hr x (word w ls) (room s ls) ∧ (room s ls).1 = s.1 ∧
    patternOf (room s ls) = image true (visited home ls) := by
  induction ls using List.reverseRecOn with
  | nil => exact ⟨p,rfl,Prod.ext f b⟩
  | append_singleton ls i ih =>
    obtain ⟨m,g,e⟩ := ih
    obtain ⟨q,j,k⟩ := Paid342.responds m (pin i)
    have h : Pair339.both (image true (visited home ls)) =
        image true (move (member i) (visited home ls)) := by
      rw [image,image,oneStepCode]
      rfl
    unfold word room visited
    rw [List.foldl_append,List.foldl_append,List.foldl_append]
    exact ⟨q,j.trans g,k.trans ((congrArg Pair339.both e).trans h)⟩

/-- The classification compares entire continuation predicates. There
    is no direct capture of a product table in the new running word. -/
theorem futures (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (u v : List Bool) :
    remaining C x (word w u) = remaining C x (word w v) ↔
      productReading (array (visited home u)) = productReading (array (visited home v)) := by
  obtain ⟨m,g,e⟩ := execute p f b u
  obtain ⟨q,l,t⟩ := execute p f b v
  refine Iff.trans ?_ (Six335.exactly _ Six335.live (visited home u) (visited home v))
  change _ ↔ panelCode true (visited home u) = panelCode true (visited home v)
  constructor
  · intro h
    exact congrArg Prod.snd (e.symm.trans ((Held320.recoverPattern m q h).trans t))
  · intro h
    exact (Held320.samePattern m q (g.trans l.symm)
      (e.trans ((congrArg (codePair true) h).trans t.symm))).2.1

theorem covers (a : Pattern) : ∃ ls, visited home ls = a := by
  refine Orbit339.allInputs (fun z => ∃ ls, visited home ls = z) ⟨[],rfl⟩ ?_ ?_ a
  · rintro z ⟨ls,rfl⟩
    refine ⟨ls ++ [true],?_⟩
    unfold visited
    rw [List.foldl_append]
    rfl
  · rintro z ⟨ls,rfl⟩
    refine ⟨ls ++ [false],?_⟩
    unfold visited
    rw [List.foldl_append]
    rfl

theorem agree (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (ls : List Bool) :
    remaining C x (word w ls) = response C x (issued true w) (visited home ls) := by
  obtain ⟨m,g,e⟩ := execute p f b ls
  obtain ⟨q,l,k⟩ := Cut339.finish p f b true (visited home ls)
  exact (Held320.samePattern m q (g.trans l.symm) (e.trans k.symm)).2.1

end Seeker.Train342

namespace Seeker.Test342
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
open Trace341 (visited)
open Train342 (pin)
open Flow342 (give reply)
open Seeker.Fifth321 (oldBit)

theorem alone (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (ls : List Bool) :
    paid C hr x (separate w ls) (apart s ls) ∧ (apart s ls).1 = s.1 ∧
    patternOf (apart s ls) = visited home ls := by
  induction ls using List.reverseRecOn with
  | nil => exact ⟨p,rfl,Prod.ext f b⟩
  | append_singleton ls i ih =>
    obtain ⟨u,g,e⟩ := ih
    have h : patternOf (after (pin i) (apart s ls)) = move (member i) (patternOf (apart s ls)) := by
      cases i
      · exact Prod.ext (signOther _ 1 0 (by decide)) (Native342.hit u 1).2.2.2
      · exact Prod.ext (Native342.hit u 0).2.2.2 (signOther _ 0 1 (by decide))
    unfold separate apart visited
    rw [List.foldl_append,List.foldl_append,List.foldl_append]
    exact ⟨turnPaid u (pin i),g,h.trans (congrArg (move (member i)) e)⟩

theorem distinguish (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (u v : List Bool) :
    (remaining C x (separate w u) = remaining C x (separate w v) ↔
      visited home u = visited home v) ∧
    (remaining C x (Train342.word w u) = remaining C x (Train342.word w v) ↔
      productReading (array (patternOf (apart s u))) =
        productReading (array (patternOf (apart s v)))) := by
  obtain ⟨d,g,e⟩ := alone p f b u
  obtain ⟨q,h,k⟩ := alone p f b v
  rw [e,k]
  refine ⟨⟨fun j => e.symm.trans ((Held320.recoverPattern d q j).trans k),?_⟩,Train342.futures p f b u v⟩
  intro j
  exact (Held320.samePattern d q (g.trans h.symm) (e.trans (j.trans k.symm))).2.1

theorem double (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (i j : Bool) :
    let ls := [i,j]
    let v := Train342.word w ls
    let y := Train342.room s ls
    paid C hr x v y ∧ signAt y 1 = (true,true) ∧
    Moments340.num s + Moments340.num y = 0 ∧
    paid C hr x (v.append oldBit) y := by
  intro ls v y
  obtain ⟨a,_,e⟩ := Train342.execute p f b ls
  have k : signAt y 1 = (true,true) := by
    have t : signAt y 1 = panelCode true (visited home ls) := congrArg Prod.snd e
    rw [t]
    unfold ls
    cases i <;> cases j <;> decide
  refine ⟨a,k,?_,(Serial326.actualRead a).2 (by change (signAt y 1).2 = true;rw [k])⟩
  change component (signAt s 1) + component (signAt y 1) = 0
  rw [b,k]
  decide

end Seeker.Test342

namespace Seeker.Rigidity342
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
open Cross342

/-- On a four-cycle of forward steps or stays, one stay forces all four. -/
theorem rigid (a b c d : Signs) (u : adjacent a b) (v : adjacent b c)
    (w : adjacent c d) (x : adjacent d a) :
    (a = b ∧ b = c ∧ c = d) ∨ (b = spin a ∧ c = spin b ∧ d = spin c ∧ a = spin d) := by
  rcases a with ⟨p,q⟩
  rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> rcases w with rfl|rfl <;> cases p <;> cases q <;> revert x <;> unfold adjacent <;> decide

theorem apart (a b : Signs) (h : adjacent a b) : ¬adjacent (spin (spin a)) b := by
  rcases a with ⟨p,q⟩
  rcases h with rfl|rfl <;>
    cases p <;> cases q <;> unfold adjacent <;> decide

theorem period (u : Signs) : spin (spin (spin (spin u))) = u := by
  rcases u with ⟨p,q⟩
  cases p <;> cases q <;> rfl

theorem rowType (Q : Pattern → Signs) (g : ∀ a, adjacent (Q a) (Q (left a))) (a : Pattern) :
    (quietRow Q a ∧ quietRow Q (left a)) ∨
    (Q (left a) = spin (Q a) ∧ Q (left (left a)) = spin (Q (left a))) := by
  have t := g (left (left (left a)))
  rw [show left (left (left (left a))) = a from Prod.ext (period _) rfl] at t
  rcases rigid _ _ _ _ (g a) (g (left a)) (g (left (left a))) t with h|h
  · exact Or.inl ⟨h.1,h.2.1⟩
  · exact Or.inr ⟨h.1,h.2.1⟩

/-- A constant row cannot touch a full row. Propagate the idle edge
    through the whole torus, without assuming stability of answers. -/
theorem horizontal (Q : Pattern → Signs)
    (l : ∀ a, adjacent (Q a) (Q (left a))) (r : ∀ a, adjacent (Q a) (Q (right a)))
    (live : ∃ a, Q (left a) ≠ Q a) : ∀ a, Q (left a) = spin (Q a) := by
  have next (a : Pattern) (h : quietRow Q a) : quietRow Q (left a) := by
    rcases rowType Q l a with e|e
    · exact e.2
    · exact False.elim ((Cross342.opposite _).2.2 (e.1.symm.trans h.symm))
  have up (a : Pattern) (h : quietRow Q a) : quietRow Q (right a) := by
    rcases rowType Q l (right a) with e|e
    · exact e.1
    · have p : Q a = Q (left (left a)) := Eq.trans h (next a h)
      have f := r (left (left a))
      rw [← p,show right (left (left a)) = left (left (right a)) from rfl,e.2,e.1] at f
      rcases r a with eq|eq
      · rw [eq] at f
        rcases f with d|d
        · exact False.elim ((Cross342.opposite _).2.1 d)
        · exact False.elim ((Cross342.opposite _).2.2 d)
      · rw [eq] at f
        exact False.elim ((Cross342.opposite _).1 f)
  have all (a : Pattern) (h : quietRow Q a) : ∀ u, quietRow Q u := by
    have steps (n : ℕ) : quietRow Q (spin^[n] a.1,a.2) := by
      induction n with
      | zero => exact h
      | succ n ih => rw [Function.iterate_succ_apply']; exact next _ ih
    have both (n : ℕ) (m : ℕ) : quietRow Q (spin^[n] a.1,spin^[m] a.2) := by
      induction m with
      | zero => exact steps n
      | succ m ih => rw [Function.iterate_succ_apply' _ m]; exact up _ ih
    have back (z : Signs) : spin^[Six335.count z.swap] z = base := by
      rcases z with ⟨p,q⟩
      cases p <;> cases q <;> rfl
    have e := both (Six335.count a.1.swap) (Six335.count a.2.swap)
    rw [back,back] at e
    exact Orbit339.allInputs (quietRow Q) e next up
  intro a
  rcases rowType Q l a with h|h
  · obtain ⟨u,f⟩ := live
    exact False.elim (f (Eq.symm (all a h.1 u)))
  · exact h.1

theorem forced (Q : Pattern → Signs)
    (localStep : ∀ a i, via (Q a) (Q (move (member i) a)))
    (used : ∀ i, ∃ a, Q (move (member i) a) ≠ Q a) :
    ∀ a i, Q (move (member i) a) = spin (Q a) := by
  have l (a : Pattern) : adjacent (Q a) (Q (left a)) := forward (localStep a true)
  have r (a : Pattern) : adjacent (Q a) (Q (right a)) := forward (localStep a false)
  intro a i
  cases i
  · obtain ⟨z,e⟩ := used false
    exact horizontal (fun u => Q u.swap) (fun u => r _) (fun u => l _)
      ⟨z.swap,e⟩ a.swap
  · exact horizontal Q l r (used true) a

end Seeker.Rigidity342

namespace Seeker.Signal342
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
open Motion330 Pulse330 Sense331
open Interface149 (Phase)

/-- The source may be sampled at any nondecreasing sequence of
    update indices, including repeated observations and missed updates. -/
theorem shape (p : Phase) (n : ℕ) :
    seen (rawAt p n) =
      if n < timeAt false p then seen (ring p) else spin (seen (ring p)) := by
  by_cases e : n < timeAt false p
  · exact Boundary331.shapes _ _ (by have := (Outcome331.bound p false).2; omega)
  · rw [if_neg e]
    obtain ⟨m,k⟩ := Nat.exists_eq_add_of_le (le_of_not_gt e)
    rw [k]
    exact First332.stays p m

/-- No assumption of activity. A constant sensor is allowed. -/
theorem atMostOne (p : Phase) (read : Signs → Bool) (f : ℕ → ℕ) (order : Monotone f)
    (n : ℕ) :
    crossings (read (seen (ring p))) (sample p read f) n ≤ 1 := by
  let a := sample p read f
  let b := read (seen (ring p))
  let c := read (spin (seen (ring p)))
  have formula (k : ℕ) : a k = if f k < timeAt false p then b else c := by
    unfold a sample
    rw [shape]
    split <;> rfl
  have trace (k : ℕ) : crossings b a (k+1) = if a k = b then 0 else 1 := by
    induction k with
    | zero => simp only [crossings,heldBefore,Nat.zero_add]; rfl
    | succ k ih =>
      rw [crossings,heldBefore,ih]
      by_cases q : a k = b
      · rw [q,if_pos rfl,Nat.zero_add]
      · have u : timeAt false p ≤ f k := by
          by_contra! lt
          exact q ((formula k).trans (if_pos lt))
        have v := u.trans (order (Nat.le_succ k))
        have w : a (k+1) = a k := by rw [formula,formula,if_neg (not_lt.mpr v),if_neg (not_lt.mpr u)]
        rw [w,if_pos rfl,Nat.add_zero]
  change crossings b a n ≤ 1
  cases n with
  | zero => simp [crossings]
  | succ k => rw [trace]; split <;> decide

theorem oneWindow {z u : Signs} (t : fromSource z u) : Cross342.via z u := by
  obtain ⟨p,read,f,r,n,h,g,s,e,d,l,w⟩ := t
  exact ⟨r,sample p read f,n,h,s,e,l,by
    unfold Cross342.fired
    rw [d]
    exact atMostOne p read f g n,w⟩

end Seeker.Signal342

namespace Seeker.Law342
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
open Cross342
open Signal342 (fromSource oneWindow)

theorem law (Q : Pattern → Signs)
    (window : ∀ a i, fromSource (Q a) (Q (move (member i) a)))
    (used : responds Q) : continueAt Q :=
  Rigidity342.forced Q (fun a i => oneWindow (window a i)) used

/-- No assumption of prior stability, exchange or equal speeds. -/
theorem classes (Q : Pattern → Signs) (run : continueAt Q) : exactClasses Q := by
  have g : Q (right (right home)) ≠ Q home := by
    have h (a : Pattern) : Q (right a) = spin (Q a) := run a false
    rw [h,h]
    exact (Cross342.opposite _).2.1
  apply Law341.fromClock _ g
  · exact ⟨xor,fun a i => by rw [run]; exact (Clock341.oneTurn _).2.1⟩
  · intro a i
    rw [run]
    exact (Clock341.oneTurn _).1

theorem anchored (Q : Pattern → Signs) (run : continueAt Q) (idle : Q home = base) :
    Q = panelCode true := by
  have prop (a : Pattern) (h : Q a = panelCode true a) (i : Bool) :
      Q (move (member i) a) = panelCode true (move (member i) a) := by
    rw [run,oneStepCode,h]
  exact funext (Orbit339.allInputs (fun a => Q a = panelCode true a)
    (idle.trans (by decide : base = panelCode true home))
    (fun a h => prop a h true) (fun a h => prop a h false))

theorem extension (Q : Pattern → Signs) (step : ∀ a i, via (Q a) (Q (move (member i) a)))
    (used : responds Q) (idle : Q home = base) :
    Q = panelCode true ∧ exactClasses Q ∧
    ∀ R : JointM →+ GaussianInt, (∀ a, R (array a) = Keep233.decode (Q a)) →
      R = Numbers328.numeric ∧ Loss318.exactOn R true ∧
      ∀ X, R (knockFirst X) = R (knockSecond X) ∧
        R (knockFirst (knockSecond X)) = -R X := by
  have h : continueAt Q := Rigidity342.forced Q step used
  have a := anchored Q h idle
  refine ⟨a,classes Q h,fun R d => ?_⟩
  rw [a] at d
  exact ⟨Signed335.only R d,Signed335.allSums _ Six335.live R d⟩

end Seeker.Law342

namespace Seeker.Fit342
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
open Trace341 (visited)
open Train342
open Six335 Sum328 Axes335

theorem valueOn (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (ls : List Bool) : signAt (room s ls) 1 = panelCode true (visited home ls) :=
  congrArg Prod.snd (Train342.execute p f b ls).2.2

theorem unique (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (R : JointM →+ GaussianInt) : fits s R ↔ R = Numbers328.numeric := by
  constructor
  · intro g
    apply Signed335.only
    intro a
    obtain ⟨ls,rfl⟩ := covers a
    rw [g ls,valueOn p f b]
  · rintro rfl ls
    rw [valueOn p f b]
    exact (decodeZero (visited home ls)).symm

theorem sums (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base) :
    (∃! R : JointM →+ GaussianInt, fits s R) ∧
    ∀ R : JointM →+ GaussianInt, fits s R →
      (∀ X, R X = productReading X) ∧ Loss318.exactOn R true ∧
      ∀ X, R (knockFirst X) = R (knockSecond X) ∧
        R (knockFirst (knockSecond X)) = -R X := by
  have h := unique p f b
  refine ⟨⟨_,(h _).mpr rfl,fun R => (h R).mp⟩,fun R r => ?_⟩
  rw [(h R).mp r]
  refine ⟨fun _ => rfl,?_⟩
  exact Signed335.allSums _ Six335.live _ (fun a => (decodeZero a).symm)

end Seeker.Fit342

namespace Seeker.Control342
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
open Native331 Flow342
open SideAndRing (knock)
open Wire342 (bothInputs pending)

/-- Even the opening feedback and the subsequent four gate updates
    on each ring can be fixed. Removing the contact changes the answer. -/
theorem withoutWire (p : paid C hr x w s) (k : Fin 2) :
    paid C hr x (w.append (localWord k)) (localEnd k s) ∧
    remaining C x (w.append (localWord k)) = remaining C x (w.append (nativeWord k)) ∧
    remaining C x (w.append (localWord k)) ≠ remaining C x (w.append (give k)) := by
  obtain ⟨a,b⟩ := Flow342.input k s
  obtain ⟨m,n⟩ := settleBoth (atPin k s)
  have u : runWith (localWord k) s (localEnd k s) := glue a m
  have l : held (rings s).1 := p.2.2.1.2.2 0
  have r : held (rings s).2 := p.2.2.1.2.2 1
  have q := turnPaid p k
  have j : rings (localEnd k s) = rings (after k s) := by
    rw [b] at n
    by_cases h : k = 0
    · rw [Wire342.offer,if_pos h] at n
      change rings (localEnd k s) =
        (knock (rings s).1,Motion330.move (rings s).2 wait4) at n
      rw [Flow342.rest _ r] at n
      refine n.trans ?_
      unfold rings
      change _ = (context89 (afterMem k s.2) 0,context89 (afterMem k s.2) 1)
      rw [contextAction,h]
      rfl
    · rw [Wire342.offer,if_neg h] at n
      change rings (localEnd k s) =
        (Motion330.move (rings s).1 wait4,knock (rings s).2) at n
      rw [Flow342.rest _ l] at n
      refine n.trans ?_
      change _ = (context89 (afterMem k s.2) 0,context89 (afterMem k s.2) 1)
      have e : k = 1 := by fin_cases k <;> first | rfl | exact False.elim (h rfl)
      rw [contextAction,e]
      rfl
  have c := Paid342.close p u (by rw [j];exact q.2.2.1.2.2 0)
    (by rw [j];exact q.2.2.1.2.2 1)
  have eq : patternOf (localEnd k s) = patternOf (after k s) :=
    congrArg (fun z : Cycle331.Rings => (Cross342.bits z.1.2,Cross342.bits z.2.2)) j
  refine ⟨c,(Held320.samePattern c q u.2.2.1 eq).2.1,?_⟩
  intro e
  obtain ⟨y,_,t⟩ := Paid342.responds p k
  have v := eq.symm.trans ((Held320.recoverPattern c y e).trans t)
  fin_cases k
  · exact (Cross342.opposite (signAt s 1)).2.2
      ((congrArg Prod.snd v).symm.trans (signOther s 0 1 (by decide)))
  · exact (Cross342.opposite (signAt s 0)).2.2
      ((congrArg Prod.fst v).symm.trans (signOther s 1 0 (by decide)))

/-- The sampling boundary matters. Two pending flips before the same
    sample cancel on this particular wire. This is a Boolean state law. -/
theorem simultaneous (u : Cycle331.Rings) (a : held u.1) (b : held u.2) :
    Wire342.route (bothInputs u) = u := by
  change (Wire342.relay (Wire342.pendingBit (Sense331.trigger u.2)) (Sense331.trigger u.1),
    Wire342.relay (Wire342.pendingBit (Sense331.trigger u.1)) (Sense331.trigger u.2)) = _
  rw [(pending _ a).2,(pending _ b).2]
  simp [Wire342.relay,Sense331.trigger]

end Seeker.Control342

namespace Seeker.Other342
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
open Native342

theorem carrySign (a : Pattern) (c i : Bool) :
    panelCode c (move (member i) a) = spin^[times c i] (panelCode c a) := by
  rcases a with ⟨⟨p,q⟩,r,t⟩
  cases c <;> cases i <;> cases p <;> cases q <;> cases r <;> cases t <;> decide

/-- A control on the original one-sign return. The capture is finished
    before counting any subsequent crossings. -/
theorem compare (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (c i : Bool) (a : Pattern) :
    let v := store w c a
    let z := finalRoom s c a
    let n := times c i
    let y := (after 1)^[n] z
    paid C hr x v z ∧ paid C hr x (Run326.straight n v) y ∧
    Cross342.fired (cell z 1) (inputAt z 1) n = n ∧
    Cross342.result (cell z 1) (inputAt z 1) n 4 = signAt y 1 ∧
    remaining C x (Run326.straight n v) = response C x (store w c) (move (member i) a) ∧
    (c = false → i = false → ∀ (d : ℕ → Bool) (m h : ℕ), 4 ≤ h →
      Cross342.result (cell z 1) d m h = signAt y 1 → 3 ≤ Cross342.fired (cell z 1) d m) := by
  intro v z n y
  obtain ⟨u,g,k⟩ := measured p f b c a
  obtain ⟨r,j,t⟩ := Run326.alone u n
  obtain ⟨q,l,e⟩ := measured p f b c (move (member i) a)
  have yz : signAt y 1 = spin^[n] (signAt z 1) := congrArg Prod.snd t
  refine ⟨u,r,number z 1 n,reads z 1 n,?_,?_⟩
  · have v₁ : signAt z 0 = base := congrArg Prod.fst k
    have v₂ : signAt z 1 = panelCode c a := congrArg Prod.snd k
    exact (Held320.samePattern r q ((j.trans g).trans l.symm)
      (t.trans ((Prod.ext v₁ ((congrArg (spin^[n]) v₂).trans
        (carrySign a c i).symm)).trans e.symm))).2.1
  · intro hc hi d m h hh hd
    have k3 : n = 3 := by unfold n; rw [hc,hi]; rfl
    rw [yz,k3] at hd
    exact Cross342.reverseNeedsThree _ (u.2.2.1.2.2 1) d m h hh hd

end Seeker.Other342

namespace Seeker.Result342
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
open Flow342 (give reply actOn)
open Trace341 (visited)
open Train342 (room)
open Test342 (separate apart)
open Control342 (localWord localEnd)
open Seeker.Fifth321 (oldBit)

theorem each (p : paid C hr x w s) : boundary C hr x w s :=
  ⟨p,Paid342.still p,fun k =>
    ⟨Paid342.exactlyOne p k,Paid342.responds p k,Control342.withoutWire p k⟩⟩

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
  obtain ⟨a,d,g,t,wr,cl,keep,task,first,extra,s,p,e,l,r,_⟩ := Result341.named C hc b
  refine ⟨a,d,g,t,wr,cl,keep,task,first,extra,s,p,e,l,r,Train342.covers,?_,
    Test342.distinguish p l r,Test342.double p l r,Fit342.sums p l r⟩
  intro ls
  obtain ⟨m,h,k⟩ := Train342.execute p l r ls
  exact ⟨each m,h,k,Train342.agree p l r ls,Test342.alone p l r ls⟩

end Seeker.Result342

namespace Seeker.Block342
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
open APFOccupant.TwoOccupants (Joint)
open APFOccupant.RankFour (Raw4 numOf raw4 fold4 section4)
open APFPaper6.TurnRule3 (Num4)
open APFPaper6.TwoWays (Joint2 pairOf)

theorem onPair (z u : GaussianInt) :
    block (APFOccupant.RankFour.rawOf z u) = pairM z u := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem blockValue (v : Joint) :
    productReading (block v) = APFOccupant.RankFour.fold v := by
  change (⟨v.a-v.d,v.c+v.b⟩ : GaussianInt) = ⟨v.a-v.d,v.b+v.c⟩
  rw [add_comm v.c]

/-- The fit to the executed receiver fixes the component law uniquely.
    Applying that law to each of the four existing blocks yields the
    original P6 fold, with the exact kernel and a section. -/
theorem transfer (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (R : JointM →+ GaussianInt) (h : Fit342.fits s R) :
    readAll R = fold4 ∧
    (∀ a d : Num4, readAll R (raw4 a d) = pairOf a d) ∧
    (∀ v u, readAll R v = readAll R u ↔ fold4 v = fold4 u) ∧
    (∀ z : Joint2, readAll R (section4 z) = z) := by
  have law := ((Fit342.sums p f b).2 R h).1
  have e : readAll R = fold4 := by
    funext v
    simp only [readAll,law,blockValue,fold4]
  rw [e]
  exact ⟨rfl,APFOccupant.RankFour.the_fold_of_the_raw_pair_is_the_paper_6_pair,
    fun _ _ => Iff.rfl,APFOccupant.RankFour.the_fold_has_a_section_with_no_division⟩

/-- The same paid trial and the exact mathematical continuation to four
    blocks. This does not postulate a simultaneous four-block instrument. -/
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
      Result342.trial C hr x w s ∧
      ∃! R : JointM →+ GaussianInt, Fit342.fits s R ∧
        readAll R = fold4 ∧
        (∀ a d : Num4, readAll R (raw4 a d) = pairOf a d) ∧
        (∀ v u, readAll R v = readAll R u ↔ fold4 v = fold4 u) ∧
        (∀ z : Joint2, readAll R (section4 z) = z) := by
  intro hr x
  obtain ⟨a,d,g,t,wr,cl,keep,task,first,extra,s,p,e,l,r,h⟩ := Result342.named C hc b
  obtain ⟨R,data,only⟩ := (Fit342.sums p l r).1
  exact ⟨a,d,g,t,wr,cl,keep,task,first,extra,s,p,e,l,r,h,R,
    ⟨data,transfer p l r R data⟩,fun S candidate => only S candidate.1⟩

end Seeker.Block342
