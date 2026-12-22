/-
name: APFSeeker_the_first_change_a_ring_shows_is_forward_and_a_joint_whose_first_settled_answer_is_backward_has_already_shown_the_forward_one_part_1
title: The first change a ring shows is forward, and a joint whose first settled answer is backward has already shown the forward one, part 1
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 330 of the packet 350 to 353 (251 sources), Closet seeker/330/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 1. After its drive changes, a held ring's first visible change is the forward quarter turn, whatever the drive does next, and at one fixed update.
 2. So a settled answer one quarter back can come only after a forward one has been shown. The original gates make three forward quarters
    before they first settle there.
 3. Both cells can be read in turn on one paid history, one at the third update and one at the ninth.
 4. A receiver that must have the backward answer and is checked only when settled agrees with the reversed joint on all paid futures. The common
    order of the outputs separates them on the way.
 Sources, in order: Drive330, Read330, Impulse330, Motion330, Pulse330, Visible330, Serial330, Single330, Return330, Repeat330, Three330,
    Fork330.
 This file is part 1 of 2. Part 2 holds the last theorems, which put the points together on the named trial.
note: Said of the original two-ring occupant and its alignment (actualJointTwo, alignTwo), or of the finite inputs named. Rows 4020 and 4021 have what that occupant does not meet; so these stand as calculations on it. That the counted joint must do such a test is not claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S330_TheVisibleSignsOfARingOnTheWayToItsNextRest_part_1
import Theorems.Thm_APFSeeker_a_receiver_of_period_four_that_leaves_the_answer_alone_on_idle_and_needs_one_earlier_flag_has_the_forward_order_and_the_product
import Definitions.Def_APFSeeker_S321_TheFourReferencesTheCancellationPanelAndTheAnswersOfOneHeldPair
import Definitions.Def_APFSeeker_S326_AReturnedAnswerHandedBackAtEitherPlaceAndTheTwoContacts
import Theorems.Thm_APFSeeker_one_fixed_rule_for_the_returned_answer_that_passes_the_one_place_sweep_is_the_product_on_all_eight_raw_joints
import Definitions.Def_APFSeeker_S328_ThePlainPanelTheKeptBitAndTheGateThatClosesOnIt
import Theorems.Thm_APFSeeker_a_receiver_that_keeps_all_eight_raw_joints_passes_the_full_service_and_every_renewal_and_the_old_copy_keeps_at_most_four_of_them
import Definitions.Def_APFSeeker_S319_TheWiresThatWriteTheProductOrTheConjugateBeforeTheCopyAndTheRenewedService
import Theorems.Thm_APFSeeker_a_detectable_simultaneous_turn_and_any_loss_force_both_the_product_and_the_shared_turn
import Theorems.Thm_APFSeeker_a_loss_and_two_surviving_distinctions_force_the_product_even_for_arbitrary_answers
import Theorems.Thm_APFSeeker_each_step_of_the_mark_meeting_preserves_the_carried_task_and_the_complete_three_key_bill
import Theorems.Thm_APFSeeker_one_full_B06_service_yields_the_certain_control_and_an_exact_boundary_on_the_later_reading
import Theorems.Thm_APFSeeker_the_eight_paid_histories_obey_the_knock_condition_for_every_choice_of_the_last_wire

set_option autoImplicit false

namespace Seeker.Any329
end Seeker.Any329
namespace Astra.Apparatus316
end Astra.Apparatus316
namespace Astra.RecordRefinement316
end Astra.RecordRefinement316
namespace Seeker.Criterion329
end Seeker.Criterion329
namespace Seeker.Cycle326
end Seeker.Cycle326
namespace Seeker.Drive330
end Seeker.Drive330
namespace Seeker.Impulse330
end Seeker.Impulse330
namespace Seeker.Motion330
end Seeker.Motion330
namespace Seeker.Order329
end Seeker.Order329
namespace Seeker.Pulse330
end Seeker.Pulse330
namespace Seeker.Read330
end Seeker.Read330
namespace Seeker.Reverse329
end Seeker.Reverse329
namespace Seeker.Rival329
end Seeker.Rival329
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
namespace Seeker.Visible330
end Seeker.Visible330
namespace Seeker.Visits329
end Seeker.Visits329

namespace Seeker.Drive330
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
open Split150 (tick feedback tickReading feedbackReading)
open APFMark.Wired

theorem segment (k : Fin 2) (s : Room) (b : Bool) :
    Executes step (part k b) s (change k s b) ∧ charge (part k b) ⊆ keys ∧
    (change k s b).1 = s.1 ∧ (change k s b).2.1 = s.2.1 ∧
    ∀ j, j ≠ k → context89 (change k s b).2 j = context89 s.2 j := by
  cases b
  · have cheap : charge (Word.single (tick k)) ⊆ keys := by
      change keptFrag _ _ _ (tick k) ∪ ∅ ⊆ _
      rw [Split150.keptTick,Finset.empty_union]
      exact Finset.empty_subset _
    have listed : (act (tick k) s).2.1 = s.2.1 := by
      funext i
      fin_cases k <;> fin_cases i <;> rfl
    exact ⟨⟨_,⟨trivial,rfl⟩,rfl⟩,cheap,rfl,listed,Profile186.other s k⟩
  · refine ⟨Erase151.runBare k s 1,Erase151.cheapBare k 1,Trace150.cutGrid k s 1,
      Trace150.cutListed k s 1,?_⟩
    intro j h
    apply (Profile186.other (act (feedback k) s) k j h).trans
    fin_cases k <;> fin_cases j
    · exact False.elim (h rfl)
    · exact congrArg readsCell (the_first_feed_back_runs_the_first_part_and_leaves_the_second s.2).2
    · exact congrArg readsCell (the_second_feed_back_runs_the_second_part_and_leaves_the_first s.2).2
    · exact False.elim (h rfl)

theorem actual (k : Fin 2) (s : Room) (u : List Bool) :
    Executes step (program k u) s (arrive k s u) ∧ charge (program k u) ⊆ keys ∧
    (arrive k s u).1 = s.1 ∧ (arrive k s u).2.1 = s.2.1 ∧
    ∀ j, j ≠ k → context89 (arrive k s u).2 j = context89 s.2 j := by
  induction u generalizing s with
  | nil => exact ⟨rfl,Finset.empty_subset _,rfl,rfl,fun _ _ => rfl⟩
  | cons b u ih =>
    obtain ⟨a,c,g,l,z⟩ := segment k s b
    obtain ⟨d,e,f,m,h⟩ := ih (change k s b)
    refine ⟨(executes_append step _ _ _ _).mpr ⟨_,a,d⟩,?_,f.trans g,m.trans l,
      fun j t => (h j t).trans (z j t)⟩
    rw [program,charge_append]
    exact Finset.union_subset c e

theorem complete (p : paid C hr x w s) (k : Fin 2) (u : List Bool) :
    Persistence307.paid C hr x (w.append (program k u)) (arrive k s u) := by
  obtain ⟨a,b,g,c,_⟩ := actual k s u
  have e : arrive k s u = (s.1,(arrive k s u).2) := Prod.ext g rfl
  rw [e] at a ⊢
  exact Meet317.attach (Meet317.weaken p) _ _ a
    (fun j => (congrArg value (congrFun c j)).trans (p.2.2.1.2.1 j)) b

end Seeker.Drive330

namespace Seeker.Read330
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
open Drive330

theorem atSign (s : Room) (k : Fin 2) (vert : Bool) :
    value (s.2.2 (pin k vert)) = answer vert (signAt s k) := by
  fin_cases k <;> cases vert <;> rfl

theorem guard (p : Persistence307.paid C hr x w s) (k : Fin 2) (vert : Bool) :
    remaining C x w ⟨gTwo,tap k vert⟩ ↔ answer vert (signAt s k) = true := by
  exact (Close318.test p (pin k vert)).trans (congrArg (· = true) (atSign s k vert)).to_iff

theorem read (p : Persistence307.paid C hr x w s) (k : Fin 2) (vert : Bool)
    (ds : drawn s) (h : answer vert (signAt s k) = true) :
    Persistence307.paid C hr x (w.append (tap k vert)) s := by
  have e : Executes step (tap k vert) s s := by
    unfold tap
    rw [Cells151.readIff]
    exact ⟨(atSign s k vert).trans h,rfl⟩
  exact Meet317.attach (s := s) p _ s.2 e ds (Cells151.cost (.inr _))

theorem atArrival (p : paid C hr x w s) (k : Fin 2) (u : List Bool) (vert : Bool) :
    (remaining C x (post w k u) ⟨gTwo,tap k vert⟩ ↔
      answer vert (signAt (arrive k s u) k) = true) ∧
    (answer vert (signAt (arrive k s u) k) = true →
      Persistence307.paid C hr x ((post w k u).append (tap k vert)) (arrive k s u)) := by
  have q := Drive330.complete p k u
  have ds : drawn (arrive k s u) := by
    intro j
    exact (congrArg value (congrFun (actual k s u).2.2.2.1 j)).trans (p.2.2.1.2.1 j)
  exact ⟨guard q _ _,read q k vert ds⟩

end Seeker.Read330

namespace Seeker.Impulse330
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
open Interface149 (Phase eight bits input)

theorem starts (p : Phase) :
    pending (bits (eight p)) (eightStep (!(input p)) (eight p)) (lag (bits (eight p))) := by
  fin_cases p <;> first
    | (change pending _ _ 3; simp only [pending]; decide)
    | (change pending _ _ 1; simp only [pending]; decide)
    | (change pending _ _ 2; simp only [pending]; decide)

theorem quiet (a : Signs) (z : Bank) (n : ℕ) (p : pending a z n)
    (u : List Bool) (h : u.length < n) : bits (run z u) = a := by
  induction n generalizing z u with
  | zero => omega
  | succ n ih =>
    rw [pending] at p
    cases u with
    | nil => exact p.1
    | cons b u => exact ih _ (p.2 b) u (Nat.lt_of_succ_lt_succ h)

theorem next (a : Signs) (z : Bank) (n : ℕ) (p : pending a z n)
    (u : List Bool) (h : u.length = n) : bits (run z u) = spin a := by
  induction n generalizing z u with
  | zero =>
    rw [List.length_eq_zero_iff.mp h]
    rw [pending] at p
    exact p
  | succ n ih =>
    rw [pending] at p
    cases u with
    | nil => contradiction
    | cons b u => exact ih _ (p.2 b) u (Nat.succ.inj h)

theorem nontrivial (a : Signs) : spin a ≠ a := by
  rcases a with ⟨b,c⟩
  cases b <;> cases c <;> decide

end Seeker.Impulse330

namespace Seeker.Motion330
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
open Impulse330
open Interface149 (Phase eight bits input)

theorem count (a : Bool) (u : List Bool) : (levels a u).length = u.length := by
  induction u generalizing a with
  | nil => rfl
  | cons b u ih => simp only [levels,List.length_cons,ih]

theorem readings (r : Raw) (u : List Bool) :
    seen (move r u) = bits (Impulse330.run r.2 (levels r.1 u)) := by
  induction u generalizing r with
  | nil => rfl
  | cons b u ih => exact ih (go r b)

theorem state (r : Raw) (h : held r) :
    ∃ i : Phase, r = (input i,eight i) := by
  obtain ⟨i,a,b⟩ := (Interface149.eightAll _ _).mp h
  exact ⟨i,Prod.ext a.symm b.symm⟩

/-- Every drive after the trigger is free. The first sign change
    occurs exactly here, independently of how the drive ends. -/
theorem onset (r : Raw) (h : held r) (u : List Bool) :
    (u.length < lag (seen r) → seen (move r (true::u)) = seen r) ∧
    (u.length = lag (seen r) → seen (move r (true::u)) = spin (seen r)) := by
  obtain ⟨i,rfl⟩ := state r h
  rw [readings]
  simp only [levels,if_true,Impulse330.run]
  exact ⟨fun t => Impulse330.quiet _ _ _ (starts i) _ (by rw [count]; exact t),
    fun t => Impulse330.next _ _ _ (starts i) _ (by rw [count]; exact t)⟩

theorem waitHere (r : Raw) (h : held r) : go r false = r :=
  Prod.ext rfl h

/-- If a final answer skipped the successor, the successor
    was already visible at a proper prefix. -/
theorem intervenes (r : Raw) (h : held r) (u : List Bool)
    (e : seen (move r u) ≠ seen r) (d : seen (move r u) ≠ spin (seen r)) :
    ∃ n < u.length, seen (move r (u.take n)) = spin (seen r) := by
  induction u with
  | nil => exact False.elim (e rfl)
  | cons b u ih =>
    cases b
    · rw [move,waitHere r h] at e d
      obtain ⟨n,t,a⟩ := ih e d
      refine ⟨n+1,Nat.succ_lt_succ t,?_⟩
      rw [List.take_succ_cons,move,waitHere r h,a]
    · have k := onset r h u
      have lt : lag (seen r) < u.length :=
        lt_of_le_of_ne (le_of_not_gt (fun t => e (k.1 t))) (fun t => d (k.2 t.symm))
      refine ⟨lag (seen r)+1,Nat.succ_lt_succ lt,?_⟩
      rw [List.take_succ_cons]
      exact (onset r h _).2 (by rw [List.length_take,Nat.min_eq_left (le_of_lt lt)])

end Seeker.Motion330

namespace Seeker.Pulse330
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
open Motion330 Interface149
open Cycle326

theorem prior (p : Phase) :
    move (ring p) back = ring (p+3) := by
  apply Prod.ext
  · fin_cases p <;> rfl
  · funext i
    fin_cases p <;> fin_cases i <;> rfl

theorem heading (p : Phase) :
    seen (ring (p+3)) = Reverse329.reverseTurn (seen (ring p)) := by
  fin_cases p <;> rfl

theorem earlier (r : Raw) (h : held r) :
    held (move r back) ∧ seen (move r back) = Reverse329.reverseTurn (seen r) := by
  obtain ⟨p,hp⟩ := Motion330.state r h
  change r = ring p at hp
  rw [hp,prior]
  exact ⟨eightHeld _,heading _⟩

theorem strict (a : Signs) :
    Reverse329.reverseTurn a ≠ a ∧ Reverse329.reverseTurn a ≠ spin a := by
  rcases a with ⟨p,q⟩
  cases p <;> cases q <;> decide

theorem append (r : Raw) (u v : List Bool) :
    move r (u ++ v) = move (move r u) v := by
  induction u generalizing r with
  | nil => rfl
  | cons b u ih => exact ih (go r b)

theorem control (r : Raw) (h : held r) (z : seen r = base) :
    seen (move r early) = Cycle326.one ∧
    seen (move r back) = Cycle326.three := by
  exact ⟨((onset r h [false,true]).2 (by rw [z]; rfl)).trans (congrArg spin z),
    (earlier r h).2.trans (congrArg Reverse329.reverseTurn z)⟩

end Seeker.Pulse330

namespace Seeker.Visible330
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
open Split150 (feedback tick tickReading feedbackReading)
open Impulse330 Drive330 Motion330

theorem applyOne (s : Room) (k : Fin 2) (b : Bool) :
    context89 (change k s b).2 k = go (context89 s.2 k) b := by
  cases b
  · exact tickReading k s
  · simp only [Drive330.change, if_true, tickReading, feedbackReading, go]

theorem circuit (s : Room) (k : Fin 2) (u : List Bool) :
    context89 (arrive k s u).2 k = move (context89 s.2 k) u := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih => rw [arrive,ih,applyOne,Motion330.move]

theorem visible (s : Room) (k : Fin 2) (u : List Bool) :
    signAt (arrive k s u) k = seen (move (context89 s.2 k) u) := by
  rw [← circuit]
  rfl

theorem compelled (p : paid C hr x w s) (k : Fin 2) (u : List Bool) :
    Persistence307.paid C hr x (w.append (program k (true::u))) (arrive k s (true::u)) ∧
    (u.length < lag (signAt s k) → signAt (arrive k s (true::u)) k = signAt s k) ∧
    (u.length = lag (signAt s k) → signAt (arrive k s (true::u)) k = spin (signAt s k)) := by
  refine ⟨Drive330.complete p _ _,?_⟩
  rw [visible]
  exact onset _ (p.2.2.1.2.2 k) u

theorem mustPass (p : paid C hr x w s) (k : Fin 2) (u : List Bool)
    (h : signAt (arrive k s u) k ≠ signAt s k)
    (b : signAt (arrive k s u) k ≠ spin (signAt s k)) :
    ∃ n < u.length,
      Persistence307.paid C hr x (w.append (program k (u.take n))) (arrive k s (u.take n)) ∧
      signAt (arrive k s (u.take n)) k = spin (signAt s k) := by
  rw [visible] at h b
  obtain ⟨n,l,a⟩ := intervenes _ (p.2.2.1.2.2 k) u h b
  exact ⟨n,l,Drive330.complete p _ _,(visible _ _ _).trans a⟩

theorem finish (p : paid C hr x w s) (k : Fin 2) (u : List Bool)
    (h : held (context89 (arrive k s u).2 k)) :
    paid C hr x (w.append (program k u)) (arrive k s u) := by
  obtain ⟨_,_,_,l,r⟩ := actual k s u
  obtain ⟨a,b,d,c⟩ := Drive330.complete p k u
  refine ⟨a,b,⟨d,?_,?_⟩,c⟩
  · intro i
    exact (congrArg value (congrFun l i)).trans (p.2.2.1.2.1 i)
  · intro j
    by_cases v : j = k
    · exact v.symm ▸ h
    · rw [r j v]
      exact p.2.2.1.2.2 j

end Seeker.Visible330

namespace Seeker.Serial330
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
open Motion330 Pulse330 Drive330 Visible330 Read330

theorem other (p : paid C hr x w s) (k : Fin 2) :
    paid C hr x (post w k back) (arrive k s back) ∧
    signAt (arrive k s back) k = Reverse329.reverseTurn (signAt s k) ∧
    ∃ n < back.length,
      Persistence307.paid C hr x (post w k (back.take n)) (arrive k s (back.take n)) ∧
      signAt (arrive k s (back.take n)) k = spin (signAt s k) := by
  obtain ⟨h,j⟩ := earlier _ (p.2.2.1.2.2 k)
  have ht : held (context89 (arrive k s back).2 k) := by rw [circuit]; exact h
  have e := (visible s k back).trans j
  refine ⟨finish p k _ ht,e,mustPass p _ _ ?_ ?_⟩
  · exact fun t => (strict (signAt s k)).1 (e.symm.trans t)
  · exact fun t => (strict (signAt s k)).2 (e.symm.trans t)

theorem following (s : Room) (k : Fin 2) (u v : List Bool) :
    arrive k s (u ++ v) = arrive k (arrive k s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih => exact ih (Drive330.change k s b)

theorem continueFrom (q : Persistence307.paid C hr x w s) (h : drawn s)
    (k : Fin 2) (v : List Bool) :
    Persistence307.paid C hr x (post w k v) (arrive k s v) := by
  obtain ⟨a,b,g,c,_⟩ := actual k s v
  have e : arrive k s v = (s.1,(arrive k s v).2) := Prod.ext g rfl
  rw [e] at a ⊢
  exact Meet317.attach q _ _ a (fun j => (congrArg value (congrFun c j)).trans (h j)) b

end Seeker.Serial330

namespace Seeker.Single330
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
open Drive330 Read330 Visible330 Order329 Cycle326
open Visits329 (endWord)
open Rival329 (code)
open Criterion329 (atVisits)

theorem identifies (p : Persistence307.paid C hr x w s) (q : Persistence307.paid C hr x v t)
    (k : Fin 2) : alike C x k w v ↔ signAt s k = signAt t k := by
  constructor
  · intro h
    have eq (vert : Bool) : answer vert (signAt s k) = answer vert (signAt t k) :=
      Bool.eq_iff_iff.mpr (((guard p k vert).symm.trans (h vert)).trans (guard q k vert))
    exact Prod.ext (eq false) (eq true)
  · intro e vert
    rw [guard p,guard q,e]

theorem forced (p : paid C hr x w s) (k : Fin 2) (u : List Bool)
    (h : single C x w k u) : signAt (arrive k s u) k = spin (signAt s k) := by
  have a := Meet317.weaken p
  have b := Drive330.complete p k u
  have d : signAt (arrive k s u) k ≠ signAt s k :=
    fun z => h.1 ((identifies a b k).mpr z.symm)
  by_contra m
  obtain ⟨n,l,q,r⟩ := mustPass p k u d m
  rcases h.2 n l with i|j
  · exact Impulse330.nontrivial _ (r.symm.trans ((identifies q a k).mp i))
  · exact m (((identifies q b k).mp j).symm.trans r)

theorem anchor (p : paid C hr x w s) (e : patternOf s = (base,base)) (f : Signs → Signs)
    (l : linked C x w f) : f base = Cycle326.one := by
  obtain ⟨u,t,h⟩ := l
  obtain ⟨_,_,_,_,_,a,_,k⟩ := Visits329.events p e f (0,true)
  have c := (identifies (Drive330.complete p 1 u) (Meet317.weaken a) 1).mp h
  have v := c.symm.trans (forced p 1 u t)
  have z : signAt s 1 = base := congrArg Prod.snd e
  rw [z] at v
  have j := (congrArg Prod.snd k).symm.trans v
  change code f (Sweep327.entry true base) = Cycle326.one at j
  rw [Rival329.lookup] at j
  exact j

theorem shortRoute (p : paid C hr x w s) (e : patternOf s = (base,base))
    (f : Signs → Signs) (t : fourAt f) (u : short (code f)) (l : linked C x w f) :
    f = spin := by
  obtain ⟨a,b⟩ := Rival329.duty f
  have v : fourAt (stepAt (code f)) := by rw [b]; exact t
  have k : stepAt (code f) base = Cycle326.one := by rw [b]; exact anchor p e f l
  have j := (Hand329.oriented _).mp ⟨a,v,u,k⟩
  rw [← b,j]
  funext z
  exact Sweep327.answer true z

theorem additiveRoute {V : Type*} [AddCommGroup V]
    (p : paid C hr x w s) (e : patternOf s = (base,base))
    (f : Signs → Signs) (t : fourAt f) (R : JointM →+ V)
    (k : atVisits C x w f R) (a : Sum329.keepsIdle R) (c : Sum328.cancels V)
    (l : linked C x w f) :
    f = spin ∧ ∀ X, R (knockFirst X) = R (knockSecond X) ∧
        R (knockFirst (knockSecond X)) = -R X := by
  obtain ⟨idleF,b⟩ := Rival329.duty f
  have v : fourAt (stepAt (code f)) := by rw [b]; exact t
  have j := (Criterion329.carries p e f t R).mp k
  have n := Sum329.negation _ R idleF j a
  have h : code f = Binding326.label true := by
    rcases Depth329.signs _ idleF v n with d|d
    · exact d
    · have bad := anchor p e f l
      rw [← b,d] at bad
      exact False.elim ((by decide : stepAt Hand329.backward base ≠ Cycle326.one) bad)
  exact Criterion329.general p e f t R k a c ((Criterion329.measured p e f t).mpr
    (by rw [h]; exact Depth329.test))

end Seeker.Single330

namespace Seeker.Return330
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
open Motion330 Drive330 Read330 Pulse330 Visible330
open Interface149 (Phase)

theorem changing (p : Phase) (i : Fin 8) (a : Bool) :
    let z := (move (ring p) (back.take (i.val+1))).2
    eightStep a z (unsettledAt p i) ≠ z (unsettledAt p i) := by
  fin_cases p <;> fin_cases i <;> first
    | exact (by decide : false ≠ true)
    | exact (by decide : true ≠ false)

theorem unstable (r : Raw) (h : held r) (n : ℕ) (lo : 0 < n) (hi : n < back.length)
    (a : Bool) : ¬ held (a,(move r (back.take n)).2) := by
  obtain ⟨p,hp⟩ := Motion330.state r h
  change r = ring p at hp
  rw [hp]
  cases n with
  | zero => omega
  | succ n =>
    change n+1 < 9 at hi
    let i : Fin 8 := ⟨n,by omega⟩
    exact fun e => changing p i a (congrFun e (unsettledAt p i))

/-- The predecessor really is the first new settled state on this
    path. Before that, an enabled forward test is already available. -/
theorem firstReturn (p : paid C hr x w s) (k : Fin 2) :
    paid C hr x (post w k back) (arrive k s back) ∧
    signAt (arrive k s back) k = Reverse329.reverseTurn (signAt s k) ∧
    (∀ n, 0 < n → n < back.length →
      Persistence307.paid C hr x (post w k (back.take n)) (arrive k s (back.take n)) ∧
      ∀ a, ¬held (a,(context89 (arrive k s (back.take n)).2 k).2)) ∧
    ¬Single330.single C x w k back := by
  obtain ⟨v,f,_⟩ := Serial330.other p k
  refine ⟨v,f,fun n l h => ⟨Drive330.complete p k _,?_⟩,?_⟩
  · rw [circuit]
    exact unstable _ (p.2.2.1.2.2 k) n l h
  · exact fun j => (strict _).2 (f.symm.trans (Single330.forced p k back j))

end Seeker.Return330

namespace Seeker.Repeat330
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
open Drive330 Pulse330 Read330
open Reverse329 (reverseTurn)
open Any329 (chain)

theorem logPaid (p : paid C hr x w s) (e : patternOf s = (base,base)) (l : List Bool) :
    paid C hr x (refWord w l) (refRoom s l) ∧ (refRoom s l).1 = s.1 ∧
    patternOf (refRoom s l) = (base,chain reverseTurn l) := by
  induction l with
  | nil => exact ⟨p,rfl,e⟩
  | cons b l ih =>
    obtain ⟨q,g,h⟩ := ih
    cases b with
    | false => exact ⟨q,g,h⟩
    | true =>
      obtain ⟨z,f,_⟩ := Return330.firstReturn q 1
      obtain ⟨_,_,u,_,other⟩ := Drive330.actual 1 (refRoom s l) back
      have d : signAt (arrive 1 (refRoom s l) back) 0 = signAt (refRoom s l) 0 :=
        congrArg Motion330.seen (other 0 (by decide))
      exact ⟨z,u.trans g,Prod.ext (d.trans (congrArg Prod.fst h))
        (f.trans (congrArg reverseTurn (congrArg Prod.snd h)))⟩

/-- Every settled log endpoint has the entire paid future of
    the corresponding actual reverse joint. At each such boundary
    the next pulse reaches a first return without a single change. -/
theorem matchesAll (p : paid C hr x w s) (e : patternOf s = (base,base)) (l : List Bool) :
    let v := refWord w l
    let y := refRoom s l
    paid C hr x v y ∧
    paid C hr x (Reverse329.script w l) (Reverse329.room s l) ∧
    remaining C x v = remaining C x (Reverse329.script w l) ∧
    paid C hr x (post v 1 back) (arrive 1 y back) ∧
    signAt (arrive 1 y back) 1 = reverseTurn (signAt y 1) ∧
    (∀ n, 0 < n → n < back.length →
      Persistence307.paid C hr x (post v 1 (back.take n)) (arrive 1 y (back.take n)) ∧
      ∀ a, ¬held (a,(context89 (arrive 1 y (back.take n)).2 1).2)) ∧
    ¬Single330.single C x v 1 back := by
  obtain ⟨q,d,j⟩ := logPaid p e l
  obtain ⟨a,t,n,_⟩ := Reverse329.native p e l
  exact ⟨q,a,(Held320.samePattern q a (d.trans t.symm) (j.trans n.symm)).2.1,
    Return330.firstReturn q 1⟩

end Seeker.Repeat330

namespace Seeker.Three330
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
open Motion330 Drive330 Read330 Pulse330 Visible330
open Interface149 (Phase)
open Impulse330 (lag)

theorem byOne (p : Phase) : counts (turns p) := by
  fin_cases p <;> unfold counts <;> decide

theorem path (p : Phase) (i : Fin 10) :
    seen (move (ring p) (back.take i.val)) = spin^[turns p i] (seen (ring p)) := by
  fin_cases p <;> fin_cases i <;> rfl

/-- Both positive tests at every gate boundary follow three
    successive forward changes. This does not require a reader
    to consult the phase or counter. -/
theorem allForward (p : paid C hr x w s) (k : Fin 2) :
    ∃ c, counts c ∧ ∀ i : Fin 10,
      Persistence307.paid C hr x (post w k (back.take i.val)) (arrive k s (back.take i.val)) ∧
      signAt (arrive k s (back.take i.val)) k = spin^[c i] (signAt s k) ∧
      ∀ a, remaining C x (post w k (back.take i.val)) ⟨gTwo,tap k a⟩ ↔
        answer a (spin^[c i] (signAt s k)) = true := by
  obtain ⟨j,h⟩ := Motion330.state _ (p.2.2.1.2.2 k)
  change context89 s.2 k = ring j at h
  refine ⟨turns j,byOne j,fun i => ?_⟩
  have e : signAt (arrive k s (back.take i.val)) k = spin^[turns j i] (signAt s k) := by
    rw [visible]
    change seen (move (context89 s.2 k) _) = spin^[turns j i] (seen (context89 s.2 k))
    rw [h,path]
  exact ⟨Drive330.complete p _ _,e,fun a =>
    ((atArrival p k _ a).1).trans (by rw [e])⟩

end Seeker.Three330

namespace Seeker.Fork330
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
open Motion330 Pulse330 Drive330 Visible330 Read330
open Interface149 (Phase eightHeld)

theorem holdStill (r : Raw) (h : held r) : move r same = r := by
  simp only [same,Motion330.move,waitHere r h]

theorem half (p : Phase) : move (ring p) across = ring (p+2) := by
  apply Prod.ext
  · fin_cases p <;> rfl
  · funext i
    fin_cases p <;> fin_cases i <;> rfl

theorem antipode (r : Raw) (h : held r) : held (move r across) ∧
    seen (move r across) = spin (spin (seen r)) := by
  obtain ⟨p,hp⟩ := Motion330.state r h
  change r = ring p at hp
  rw [hp,half]
  exact ⟨eightHeld _,by fin_cases p <;> rfl⟩

theorem branches (p : paid C hr x w s) (k : Fin 2) :
    let y := after k s
    let v := first w k
    paid C hr x v y ∧ signAt y k = spin (signAt s k) ∧
    paid C hr x (post v k same) (arrive k y same) ∧
    paid C hr x (post v k across) (arrive k y across) ∧
    signAt (arrive k y same) k = spin (signAt s k) ∧
    signAt (arrive k y across) k = Reverse329.reverseTurn (signAt s k) ∧
    (arrive k y same).1 = (arrive k y across).1 ∧
    (arrive k y same).2.1 = (arrive k y across).2.1 ∧
    remaining C x (post v k same) ≠ remaining C x (post v k across) := by
  intro y v
  have q : paid C hr x v y := turnPaid p k
  have a : signAt y k = spin (signAt s k) := signTurn s p.2.2.1.2.2 k
  have g := q.2.2.1.2.2 k
  obtain ⟨ht,hz⟩ := antipode _ g
  have left : context89 (arrive k y same).2 k = context89 y.2 k :=
    (circuit y k same).trans (holdStill _ g)
  have r := finish q k same (by rw [left]; exact g)
  have t := finish q k across (by rw [circuit]; exact ht)
  have b : signAt (arrive k y same) k = spin (signAt s k) := (congrArg Motion330.seen left).trans a
  have c : signAt (arrive k y across) k = Reverse329.reverseTurn (signAt s k) :=
    (visible y k across).trans (hz.trans (congrArg (fun d => spin (spin d)) a))
  have i := (actual k y same).2.2
  have j := (actual k y across).2.2
  refine ⟨q,a,r,t,b,c,i.1.trans j.1.symm,i.2.1.trans j.2.1.symm,?_⟩
  intro eq
  unfold Read330.post at eq
  have eqb (vert : Bool) : answer vert (spin (signAt s k)) = answer vert (Reverse329.reverseTurn (signAt s k)) := by
    rw [← b,← c]
    apply Bool.eq_iff_iff.mpr
    rw [← guard (Meet317.weaken r),← guard (Meet317.weaken t),eq]
  exact (strict _).2 (Prod.ext (eqb false).symm (eqb true).symm)

end Seeker.Fork330
