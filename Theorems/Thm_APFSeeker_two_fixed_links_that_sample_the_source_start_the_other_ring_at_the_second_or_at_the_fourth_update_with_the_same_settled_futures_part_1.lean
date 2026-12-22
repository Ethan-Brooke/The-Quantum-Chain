/-
name: APFSeeker_two_fixed_links_that_sample_the_source_start_the_other_ring_at_the_second_or_at_the_fourth_update_with_the_same_settled_futures_part_1
title: Two fixed links that sample the source start the other ring at the second or at the fourth update, with the same settled futures, part 1
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 331 of the packet 350 to 353 (251 sources), Closet seeker/331/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 1. Two fixed links look at the source ring as it stands at every update. One starts the receiving ring at the second update and one at the fourth.
 2. Both rings end one forward quarter on. After any number of contacts the two links have the same paid futures at rest, at the same price.
 3. So a common direction of turn does not settle when the receiver answers. The receiver's own cells tell the two links apart on the way.
 4. A fixed reading of the source that changes in every knock changes at the first visible change of the signs just when, along each knock, equal
    visible signs give it equal values.
 Sources, in order: Sense331, Port331, Wire331, Cycle331, Outcome331, Native331, Sample331, Pair331, March331, After331, Two331,
    Sampled331, Cost331, Back331, Inside331, Serial331, Compare331, Respond331, Scope331, Boundary331.
 This file is part 1 of 2. Part 2 holds the last theorems, which put the points together on the named trial.
note: Said of the original two-ring occupant and its alignment (actualJointTwo, alignTwo), or of the finite inputs named. Rows 4020 and 4021 have what that occupant does not meet; so these stand as calculations on it. That the counted joint must do such a test is not claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S331_TheTwoLinksThatSampleTheSourceAsItStands_part_1
import Theorems.Thm_APFSeeker_the_first_change_a_ring_shows_is_forward_and_a_joint_whose_first_settled_answer_is_backward_has_already_shown_the_forward_one_part_1
import Theorems.Thm_APFSeeker_a_receiver_that_keeps_all_eight_raw_joints_passes_the_full_service_and_every_renewal_and_the_old_copy_keeps_at_most_four_of_them
import Theorems.Thm_APFSeeker_a_receiver_of_period_four_that_leaves_the_answer_alone_on_idle_and_needs_one_earlier_flag_has_the_forward_order_and_the_product
import Definitions.Def_APFSeeker_S326_AReturnedAnswerHandedBackAtEitherPlaceAndTheTwoContacts
import Definitions.Def_APFSeeker_S321_TheFourReferencesTheCancellationPanelAndTheAnswersOfOneHeldPair
import Definitions.Def_APFSeeker_S319_TheWiresThatWriteTheProductOrTheConjugateBeforeTheCopyAndTheRenewedService
import Theorems.Thm_APFSeeker_a_detectable_simultaneous_turn_and_any_loss_force_both_the_product_and_the_shared_turn
import Theorems.Thm_APFSeeker_a_loss_and_two_surviving_distinctions_force_the_product_even_for_arbitrary_answers
import Theorems.Thm_APFSeeker_each_step_of_the_mark_meeting_preserves_the_carried_task_and_the_complete_three_key_bill
import Theorems.Thm_APFSeeker_one_full_B06_service_yields_the_certain_control_and_an_exact_boundary_on_the_later_reading
import Theorems.Thm_APFSeeker_the_eight_paid_histories_obey_the_knock_condition_for_every_choice_of_the_last_wire

set_option autoImplicit false

namespace Seeker.After331
end Seeker.After331
namespace Astra.Apparatus316
end Astra.Apparatus316
namespace Astra.RecordRefinement316
end Astra.RecordRefinement316
namespace Seeker.Cycle331
end Seeker.Cycle331
namespace Seeker.Drive330
end Seeker.Drive330
namespace Seeker.Impulse330
end Seeker.Impulse330
namespace Seeker.Inside331
end Seeker.Inside331
namespace Seeker.March331
end Seeker.March331
namespace Seeker.Motion330
end Seeker.Motion330
namespace Seeker.Native331
end Seeker.Native331
namespace Seeker.Pair331
end Seeker.Pair331
namespace Seeker.Port331
end Seeker.Port331
namespace Seeker.Pulse330
end Seeker.Pulse330
namespace Seeker.Read330
end Seeker.Read330
namespace Seeker.Sample331
end Seeker.Sample331
namespace Seeker.Sampled331
end Seeker.Sampled331
namespace Seeker.Scope331
end Seeker.Scope331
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
namespace Seeker.Two331
end Seeker.Two331
namespace Seeker.Wire331
end Seeker.Wire331

namespace Seeker.Sense331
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
open Motion330 Impulse330 Pulse330
open Interface149 (Phase)

theorem atRest (r : Raw) (h : held r) :
    edge r.2 = pair r.2 ∧ edge r.2 = !r.1 ∧
    ∀ d, sense d r = edge r.2 ∧ fire d r = false := by
  obtain ⟨p,q⟩ := Motion330.state r h
  rw [q]
  fin_cases p <;> refine ⟨rfl,rfl,fun d => ?_⟩ <;> cases d <;> exact ⟨rfl,rfl⟩

theorem firstEdge (r : Raw) (h : held r) (d : Bool) :
    sense d (trigger r) = sense d r := by
  obtain ⟨p,q⟩ := Motion330.state r h
  rw [q]
  fin_cases p <;> cases d <;> rfl

theorem fireTable (d : Bool) (p : Phase) (i : Fin 4) :
    fire d (rawAt p i.val) = decide (i.val + 1 = timeAt d p) := by
  cases d <;> fin_cases p <;> fin_cases i <;> rfl

theorem settle (p : Phase) : rawAt p 4 = ring (p+1) := by
  apply Prod.ext
  · fin_cases p <;> rfl
  · funext j
    fin_cases p <;> fin_cases j <;> rfl

theorem firstSign (p : Phase) (i : Fin 4) :
    seen (rawAt p (i.val+1)) =
      (if i.val+1 < timeAt false p then seen (ring p) else spin (seen (ring p))) := by
  fin_cases p <;> fin_cases i <;> rfl

theorem order (p : Phase) : timeAt false p ≤ timeAt true p := by
  fin_cases p <;> decide

end Seeker.Sense331

namespace Seeker.Port331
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
open APFMark.Inside (drawCell)
open Fiber220 (toggle)
open Sense331

theorem inv (s : Room) (x : Expr) : readE s (.cross x) = !readE s x := rfl

theorem nor (s : Room) (x y : Expr) :
    readE s (no x y) = nor2 (readE s x) (readE s y) := rfl

theorem flipBit (s : Room) (x y : Expr) :
    readE s (toggle x y) = (readE s x != readE s y) := by
  change readE s (no (no x y) (both x y)) = _
  simp only [both,nor,inv]
  cases readE s x <;> cases readE s y <;> rfl

theorem truth (s : Room) (d : Bool) (a v u : Expr) :
    readE s (select d a v u) = choose d (readE s a) (readE s v) (readE s u) := by
  cases d
  · rfl
  · simp only [select,if_true,flipBit,both,nor,inv]
    cases readE s a <;> cases readE s v <;> cases readE s u <;> rfl

theorem arms (s : Room) (d : Bool) (a b c e : Expr) :
    readE s (arm d a b c e) =
      choose d (context89 s.2 1).1 (readE s b != readE s e) (readE s a == readE s c) := by
  rw [arm,truth,inv,flipBit,flipBit]
  have eq (x y : Bool) : (!(x != y)) = (x == y) := by cases x <;> cases y <;> rfl
  rw [eq]
  rfl

/-- Both expressions are functions of the current raw cells. -/
theorem now (s : Room) (d : Bool) :
    readE s (contact d) = fire d (context89 s.2 1) := by
  rw [contact,flipBit,old,next,arms,arms]
  rfl

end Seeker.Port331

namespace Seeker.Wire331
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
open APFMark.Inside (a_listed_cell_drawn_is_that_cell)
open Return304 (oneWire push instruction runOne)
open Sense331 Port331

theorem side (d : Bool) (s : Room) :
    (pushAt d s).1 = s.1 ∧ (pushAt d s).2.1 = s.2.1 :=
  ⟨rfl, funext (a_listed_cell_drawn_is_that_cell twoModulators.dims s.2)⟩

theorem cost (d : Bool) : charge (send d) ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (oneWire (link d)) ∪ ∅ ⊆ _
  rw [Finset.union_empty]
  exact Dispatch.wireCost _

theorem source (d : Bool) (s : Room) :
    context89 (pushAt d s).2 1 = context89 s.2 1 := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> rfl

theorem receive (d : Bool) (s : Room) :
    context89 (pushAt d s).2 0 =
    (if fire d (context89 s.2 1) then !(context89 s.2 0).1 else (context89 s.2 0).1,
      (context89 s.2 0).2) := by
  apply Prod.ext
  · change readE s (Fiber220.toggle (Port331.contact d) (.var 2)) =
      if fire d (context89 s.2 1) then !(context89 s.2 0).1 else (context89 s.2 0).1
    rw [flipBit,Port331.now]
    change (fire d (context89 s.2 1) != (context89 s.2 0).1) = _
    cases fire d (context89 s.2 1) <;> cases (context89 s.2 0).1 <;> rfl
  · funext i
    fin_cases i <;> rfl

end Seeker.Wire331

namespace Seeker.Cycle331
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
open Motion330 Interface149 Pulse330 Sense331

theorem nextRound (d : Bool) (n : ℕ) (r : Rings) :
    rounds d (n+1) r = stepPair d (rounds d n r) :=
  Function.iterate_succ_apply' _ _ _

theorem source (d : Bool) (n : ℕ) (r : Raw) (p : Phase) :
    (rounds d n (r,ring p)).2 = rawAt p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nextRound,stepPair]
    exact (congrArg advance ih).trans (Function.iterate_succ_apply' advance n _).symm

theorem holdsQuiet (r : Rings) (h : held r.1) (j : held r.2) (d : Bool) :
    stepPair d r = r := by
  rw [stepPair,((atRest _ j).2.2 d).2,waitHere _ h]
  exact Prod.ext rfl (waitHere _ j)

theorem settledAlways (p : Phase) (n : ℕ) :
    rawAt p (4+n) = ring (p+1) := by
  induction n with
  | zero => exact Sense331.settle _
  | succ n ih =>
    rw [← Nat.add_assoc,rawAt,Function.iterate_succ_apply']
    change advance (rawAt p (4+n)) = _
    rw [ih]
    exact waitHere _ (eightHeld _)

theorem once (p : Phase) (n : ℕ) (d : Bool) :
    fire d (rawAt p n) = decide (n+1 = timeAt d p) := by
  by_cases h : n < 4
  · exact fireTable d p ⟨n,h⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [settledAlways,((atRest (ring (p+1)) (eightHeld (p+1))).2.2 d).2]
  have b : timeAt d p ≤ 4 := by cases d <;> fin_cases p <;> decide
  exact (decide_eq_false (by omega)).symm

theorem inputStep (r : Raw) (p : Phase) (n : ℕ) (d : Bool) :
    (rounds d (n+1) (r,ring p)).1 =
      go (rounds d n (r,ring p)).1 (decide (n+1 = timeAt d p)) := by
  rw [nextRound, stepPair,source,once]

end Seeker.Cycle331

namespace Seeker.Outcome331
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
open Motion330 Pulse330 Sense331 Cycle331
open Interface149 (Phase eightHeld)

theorem bound (p : Phase) (d : Bool) : 1 ≤ timeAt d p ∧ timeAt d p ≤ 4 := by
  cases d <;> fin_cases p <;> decide

theorem before (q p : Phase) (d : Bool) (n : ℕ) (lt : n < timeAt d p) :
    (rounds d n (ring q,ring p)).1 = ring q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [inputStep,decide_eq_false (ne_of_lt lt),ih (by omega)]
    exact waitHere _ (eightHeld _)

theorem afterFire (q p : Phase) (d : Bool) (m : ℕ) :
    (rounds d (timeAt d p+m) (ring q,ring p)).1 = rawAt q (1+m) := by
  induction m with
  | zero =>
    have b := bound p d
    let a := timeAt d p - 1
    have e : timeAt d p + 0 = a+1 := by dsimp [a]; omega
    rw [e,inputStep,before q p d a (by dsimp [a]; omega),decide_eq_true (by omega)]
    rfl
  | succ m ih =>
    rw [← Nat.add_assoc,inputStep,decide_eq_false (by omega),ih,← Nat.add_assoc]
    exact (Function.iterate_succ_apply' advance (1+m) (trigger (ring q))).symm

theorem settled (q p : Phase) (d : Bool) (n : ℕ) (h : 7 ≤ n) :
    rounds d n (ring q,ring p) = (ring (q+1),ring (p+1)) := by
  apply Prod.ext
  · have b := bound p d
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show timeAt d p ≤ n by omega)
    rw [hm,afterFire]
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 4 ≤ 1+m by omega)
    rw [hj,settledAlways]
  · rw [source]
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n by omega)
    rw [hj,settledAlways]

end Seeker.Outcome331

namespace Seeker.Native331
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
open Drive330 Motion330 Pulse330 Sense331 Cycle331 Wire331
open Split150 (feedback tick tickReading feedbackReading)
open Return304 (runOne)
open APFMark.Wired

theorem glue {u v : Offer} (a : runWith u s y) (b : runWith v y t) :
    runWith (u.append v) s t := by
  refine ⟨(executes_append step _ _ _ _).mpr ⟨y,a.1,b.1⟩,?_,
    b.2.2.1.trans a.2.2.1,b.2.2.2.trans a.2.2.2⟩
  rw [charge_append]
  exact Finset.union_subset a.2.1 b.2.1

theorem startHere (s : Room) :
    runWith opening s (startAt s) ∧ rings (startAt s) = beginAt (rings s) := by
  have l : (startAt s).2.1 = s.2.1 := by
    funext i
    fin_cases i <;> rfl
  refine ⟨⟨⟨_,⟨trivial,rfl⟩,rfl⟩,?_,rfl,l⟩,Prod.ext ?_ (feedbackReading 1 s)⟩
  · change keptFrag gTwo gTwo gTwo (feedback 1) ∪ ∅ ⊆ _
    rw [Finset.union_empty]
    exact Dispatch.wireCost _
  · exact congrArg readsCell (the_second_feed_back_runs_the_second_part_and_leaves_the_first s.2).2

theorem oneBeat (d : Bool) (s : Room) :
    runWith (beat d) s (applyBeat d s) ∧
    rings (applyBeat d s) = stepPair d (rings s) := by
  obtain ⟨g,h⟩ := Wire331.side d s
  have u : runWith (send d) s (pushAt d s) := ⟨runOne _ _,Wire331.cost _,g,h⟩
  obtain ⟨a,b,c,f,l⟩ := Drive330.segment 1 (pushAt d s) false
  obtain ⟨j,k,m,n,v⟩ := Drive330.segment 0 (Drive330.change 1 (pushAt d s) false) false
  refine ⟨glue (glue u ⟨a,b,c,f⟩) ⟨j,k,m,n⟩,Prod.ext ?_ ?_⟩
  · change context89 (applyBeat d s).2 0 = go (context89 s.2 0) (fire d (context89 s.2 1))
    rw [applyBeat,Visible330.applyOne,l 0 (by decide),Wire331.receive]
    rfl
  · change context89 (applyBeat d s).2 1 = advance (context89 s.2 1)
    rw [applyBeat,v 1 (by decide),Visible330.applyOne,Wire331.source]
    rfl

end Seeker.Native331

namespace Seeker.Sample331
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
open APFMark.Inside (a_listed_cell_drawn_is_that_cell)
open Return304 (oneWire push instruction runOne)
open Sense331 Port331 Native331

theorem side (d : Bool) (s : Room) :
    (pushAt d s).1 = s.1 ∧ (pushAt d s).2.1 = s.2.1 :=
  ⟨rfl, funext (a_listed_cell_drawn_is_that_cell twoModulators.dims s.2)⟩

theorem cost (d : Bool) : charge (send d) ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (oneWire (link d)) ∪ ∅ ⊆ _
  rw [Finset.union_empty]
  exact Dispatch.wireCost _

theorem source (d : Bool) (s : Room) :
    context89 (pushAt d s).2 1 = context89 s.2 1 := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> rfl

theorem receive (d : Bool) (s : Room) :
    context89 (pushAt d s).2 0 =
    (if sense d (context89 s.2 1) then !(context89 s.2 0).1 else (context89 s.2 0).1,
      (context89 s.2 0).2) := by
  apply Prod.ext
  · change readE s (Fiber220.toggle (Port331.old d) (.var 2)) =
      if sense d (context89 s.2 1) then !(context89 s.2 0).1 else (context89 s.2 0).1
    rw [flipBit,old,Port331.arms]
    change (sense d (context89 s.2 1) != (context89 s.2 0).1) = _
    cases sense d (context89 s.2 1) <;> cases (context89 s.2 0).1 <;> rfl
  · funext i
    fin_cases i <;> rfl

/-- A single physical sample. The wire reads only cells as they stand. -/
theorem useOne (d : Bool) (s : Room) : runWith (send d) s (pushAt d s) :=
  ⟨runOne _ _,cost _,side _ _⟩

theorem key (d : Bool) :
    charge (send d) = {inrE gTwo 0} := by
  classical
  change (APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators (link d))).map (inrE gTwo) ∪ ∅ = _
  have h : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators (link d)) = {0} := by
    ext i
    rw [APFMark.Words.what_a_wire_keeps,Finset.mem_singleton]
    fin_cases i
    · let z : Memory := (fun _ => .blank,fun j =>
        if j.val = 13 then .cross .blank else .blank)
      refine ⟨fun _ => rfl,fun _ => ⟨z,?_⟩⟩
      cases d <;> exact (by decide : false ≠ true)
    · constructor
      · rintro ⟨z,hz⟩
        exact False.elim (hz rfl)
      · intro u
        exact False.elim ((by decide : (1 : Fin 2) ≠ 0) u)
  rw [h,Finset.map_singleton,Finset.union_empty]

end Seeker.Sample331

namespace Seeker.Pair331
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
open Drive330 Motion330 Pulse330 Sense331 Cycle331 Native331 Sample331

theorem run (d : Bool) (s : Room) : runWith (block d) s (output d s) := by
  obtain ⟨a,b,c,f,_⟩ := Drive330.segment 1 (pushAt d s) false
  obtain ⟨j,k,m,n,_⟩ := Drive330.segment 0 (pushAt d (between d s)) false
  exact glue (glue (glue (useOne d s) ⟨a,b,c,f⟩) (useOne d (between d s))) ⟨j,k,m,n⟩

theorem one (d : Bool) : charge (block d) = {inrE gTwo 0} := by
  have k (i : Fin 2) : charge (Drive330.part i false) = ∅ := by
    change keptFrag gTwo gTwo gTwo (Split150.tick i) ∪ ∅ = _
    rw [Split150.keptTick,Finset.union_empty]
  rw [block,charge_append,charge_append,charge_append,Sample331.key,k,k]
  simp

theorem middle (d : Bool) (s : Room) :
    context89 (between d s).2 0 = turnIf (sense d (rings s).2) (rings s).1 ∧
    context89 (between d s).2 1 = advance (rings s).2 := by
  unfold between
  rw [(Drive330.segment 1 (pushAt d s) false).2.2.2.2 0 (by decide),
    Sample331.receive,Visible330.applyOne,Sample331.source]
  exact ⟨rfl,rfl⟩

theorem twice (a b : Bool) (r : Raw) :
    advance (turnIf b (turnIf a r)) = go r (a != b) := by
  rcases r with ⟨c,z⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem acts (d : Bool) (s : Room) : rings (output d s) = stepPair d (rings s) := by
  obtain ⟨a,b⟩ := middle d s
  apply Prod.ext
  · change context89 (output d s).2 0 = go (rings s).1 (fire d (rings s).2)
    rw [output,Visible330.applyOne,Sample331.receive,a,b]
    exact twice _ _ _
  · change context89 (output d s).2 1 = advance (rings s).2
    rw [output,(Drive330.segment 0 _ false).2.2.2.2 1 (by decide),Sample331.source,b]

end Seeker.Pair331

namespace Seeker.March331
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
open Drive330 Motion330 Pulse330 Sense331 Cycle331 Native331
open Interface149 (Phase eightHeld)

theorem travel (d : Bool) (s : Room) (n : ℕ) :
    runWith (trace d n) s (cut d s n) ∧
    rings (cut d s n) = rounds d n (rings s) := by
  induction n with
  | zero => exact startHere s
  | succ n ih =>
    refine ⟨glue ih.1 (oneBeat d _).1,?_⟩
    rw [cut,(oneBeat d _).2,ih.2,nextRound]

theorem stages (p : paid C hr x w s) (d : Bool) (n : ℕ) :
    Persistence307.paid C hr x (path w d n) (cut d s n) ∧
    drawn (cut d s n) := by
  obtain ⟨a,b,g,c⟩ := (travel d s n).1
  have t : drawn (cut d s n) :=
    fun j => (congrArg value (congrFun c j)).trans (p.2.2.1.2.1 j)
  refine ⟨?_,t⟩
  have e : cut d s n = (s.1,(cut d s n).2) := Prod.ext g rfl
  rw [e] at a ⊢
  exact Meet317.attach (Meet317.weaken p) _ _ a t b

theorem allHeld (p : paid C hr x w s) :
    ∃ q i : Phase, rings s = (ring q,ring i) := by
  obtain ⟨q,h⟩ := Motion330.state _ (p.2.2.1.2.2 0)
  obtain ⟨i,k⟩ := Motion330.state _ (p.2.2.1.2.2 1)
  exact ⟨q,i,Prod.ext h k⟩

theorem endRings (d : Bool) (n : ℕ) (hn : 7 ≤ n)
    (q i : Phase) (e : rings s = (ring q,ring i)) :
    rings (cut d s n) = (ring (q+1),ring (i+1)) := by
  rw [(travel d s n).2,e,Outcome331.settled _ _ _ _ hn]

theorem complete (p : paid C hr x w s) (d : Bool) (n : ℕ) (hn : 7 ≤ n) :
    paid C hr x (path w d n) (cut d s n) := by
  obtain ⟨q,i,h⟩ := allHeld p
  have z := endRings d n hn q i h
  obtain ⟨⟨a,b,f,g⟩,t⟩ := stages p d n
  refine ⟨a,b,⟨f,t,?_⟩,g⟩
  intro j
  fin_cases j
  · have v : context89 (cut d s n).2 0 = ring (q+1) := congrArg Prod.fst z
    exact (congrArg held v).mpr (eightHeld _)
  · have v : context89 (cut d s n).2 1 = ring (i+1) := congrArg Prod.snd z
    exact (congrArg held v).mpr (eightHeld _)

end Seeker.March331

namespace Seeker.After331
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
open Motion330 Pulse330 Sense331 Cycle331 Native331 March331
open Interface149 (Phase)
open Read330 (tap)

theorem shift (i : Phase) : seen (ring (i+1)) = spin (seen (ring i)) := by
  fin_cases i <;> rfl

theorem readPair (s : Room) :
    patternOf s = (seen (rings s).1,seen (rings s).2) := rfl

theorem transfer (p : paid C hr x w s) (d : Bool) (n : ℕ) (h : 7 ≤ n) :
    paid C hr x (path w d n) (cut d s n) ∧ (cut d s n).1 = s.1 ∧
    patternOf (cut d s n) = together (patternOf s) := by
  obtain ⟨q,i,j⟩ := allHeld p
  refine ⟨March331.complete p d n h,(travel d s n).1.2.2.1,?_⟩
  rw [readPair,endRings d n h q i j,readPair s,j]
  exact Prod.ext (shift q) (shift i)

theorem congruent (p : paid C hr x w s) (a b : Bool) (n m : ℕ)
    (u : 7 ≤ n) (v : 7 ≤ m) :
    rings (cut a s n) = rings (cut b s m) ∧
    remaining C x (path w a n) = remaining C x (path w b m) := by
  obtain ⟨q,i,j⟩ := allHeld p
  obtain ⟨k,g,h⟩ := transfer p a n u
  obtain ⟨r,t,f⟩ := transfer p b m v
  exact ⟨(endRings a n u q i j).trans (endRings b m v q i j).symm,
    (Held320.samePattern k r (g.trans t.symm) (h.trans f.symm)).2.1⟩

theorem repeats (p : paid C hr x w s) (d : Bool) (n : ℕ) :
    paid C hr x (replay d w n) (again d s n) ∧ (again d s n).1 = s.1 ∧
      patternOf (again d s n) = together^[n] (patternOf s) := by
  induction n with
  | zero => exact ⟨p,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,b,c⟩ := transfer ih.1 d 7 le_rfl
    refine ⟨a,b.trans ih.2.1,?_⟩
    rw [again,c,ih.2.2,Function.iterate_succ_apply']

theorem allLogs (p : paid C hr x w s) (n : ℕ) :
    remaining C x (replay false w n) = remaining C x (replay true w n) := by
  obtain ⟨a,b,j⟩ := repeats p false n
  obtain ⟨c,d,k⟩ := repeats p true n
  exact (Held320.samePattern a c (b.trans d.symm) (j.trans k.symm)).2.1

end Seeker.After331

namespace Seeker.Two331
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
open Native331 March331 Pulse330 Motion330 Cycle331 Sense331 After331
open Interface149 (Phase)
open Read330 (tap)

theorem prepare (p : paid C hr x w s) (e : patternOf s = (base,base)) :
    paid C hr x (setWord w) (setRoom s) ∧
    rings (setRoom s) = (ring 3,ring 1) := by
  obtain ⟨j,g,k⟩ := Check329.ordinary p e [true,true]
  have q : paid C hr x (setWord w) (setRoom s) := j
  obtain ⟨a,b,h⟩ := March331.allHeld q
  have z : patternOf (setRoom s) = (base,Cycle326.two) := k
  rw [After331.readPair,h] at z
  have i : a = 3 := by
    have ha : seen (ring a) = base := congrArg Prod.fst z
    revert ha
    fin_cases a <;> decide
  have r : b = 1 := by
    have hb : seen (ring b) = Cycle326.two := congrArg Prod.snd z
    revert hb
    fin_cases b <;> decide
  rw [i,r] at h
  exact ⟨q,h⟩

theorem raw (e : rings s = (ring 3,ring 1)) (d : Bool) (n : ℕ) :
    rings (cut d s n) = rounds d n (ring 3,ring 1) := by
  rw [(travel d s n).2,e]

theorem event (e : rings s = (ring 3,ring 1)) (d : Bool) :
    signAt (cut d s 1) 1 = Cycle326.two ∧
    signAt (cut d s 2) 1 = Cycle326.three ∧
    (rings (cut d s 2)).2 = rawAt 1 2 ∧
    (rings (cut d s 2)).1.1 = d ∧
    signAt (cut d s 4) 0 = (if d then base else Cycle326.one) := by
  change seen (rings (cut d s 1)).2 = _ ∧ seen (rings (cut d s 2)).2 = _ ∧
    _ ∧ _ ∧ seen (rings (cut d s 4)).1 = _
  rw [raw e d 1,raw e d 2,raw e d 4]
  cases d <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem waiting (e : rings s = (ring 3,ring 1)) :
    (rings (cut true s 2)).1 = (rings s).1 ∧
    (rings (cut true s 3)).1 = (rings s).1 ∧
    (rings (cut false s 2)).1 ≠ (rings s).1 := by
  rw [raw e true 2,raw e true 3,raw e false 2,e]
  exact ⟨Outcome331.before 3 1 true 2 (by decide),Outcome331.before 3 1 true 3 (by decide),
    fun k => (by decide : false ≠ true) (congrArg Prod.fst k)⟩

theorem earlyTest (p : paid C hr x w s) (e : rings s = (ring 3,ring 1)) (d : Bool) :
    (remaining C x (path w d 2) ⟨gTwo,Cells151.readCell (.inr 0)⟩ ↔ d = true) ∧
    (remaining C x (path w d 4) ⟨gTwo,tap 0 false⟩ ↔ d = false) := by
  constructor
  · exact (Close318.test (stages p d 2).1 0).trans
      (congrArg (· = true) (event e d).2.2.2.1).to_iff
  · rw [Read330.guard (stages p d 4).1,(event e d).2.2.2.2]
    cases d <;> decide

end Seeker.Two331

namespace Seeker.Sampled331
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
open Drive330 Motion330 Pulse330 Sense331 Cycle331 Native331
open Pair331 (block output)

theorem travel (d : Bool) (s : Room) (n : ℕ) :
    runWith (trace d n) s (cut d s n) ∧
    rings (cut d s n) = rounds d n (rings s) := by
  induction n with
  | zero => exact startHere s
  | succ n ih =>
    refine ⟨glue ih.1 (Pair331.run d _),?_⟩
    rw [cut,Pair331.acts d _,ih.2,nextRound]

theorem stages (p : paid C hr x w s) (d : Bool) (n : ℕ) :
    Persistence307.paid C hr x (path w d n) (cut d s n) ∧
    drawn (cut d s n) := by
  obtain ⟨a,b,g,c⟩ := (travel d s n).1
  have t : drawn (cut d s n) :=
    fun j => (congrArg value (congrFun c j)).trans (p.2.2.1.2.1 j)
  refine ⟨?_,t⟩
  have e : cut d s n = (s.1,(cut d s n).2) := Prod.ext g rfl
  rw [e] at a ⊢
  exact Meet317.attach (Meet317.weaken p) _ _ a t b

/-- The sampled and combinational wires agree at every complete
    beat on the two ring contexts. The raw syntax may differ. -/
theorem corresponds (d : Bool) (s : Room) (n : ℕ) :
    rings (cut d s n) = rings (March331.cut d s n) :=
  (travel d s n).2.trans (March331.travel d s n).2.symm

theorem finalSame (p : paid C hr x w s) (d : Bool) (n : ℕ) (h : 7 ≤ n) :
    paid C hr x (path w d n) (cut d s n) ∧
    remaining C x (path w d n) = remaining C x (March331.path w d n) := by
  have k := March331.complete p d n h
  have g := corresponds d s n
  have c : context89 (cut d s n).2 = context89 (March331.cut d s n).2 := by
    funext j
    fin_cases j
    · exact congrArg Prod.fst g
    · exact congrArg Prod.snd g
  obtain ⟨⟨a,b,f,u⟩,t⟩ := stages p d n
  have v : paid C hr x (path w d n) (cut d s n) :=
    ⟨a,b,⟨f,t,by rw [c]; exact k.2.2.1.2.2⟩,u⟩
  have j : patternOf (cut d s n) = patternOf (March331.cut d s n) := by
    rw [After331.readPair,After331.readPair (March331.cut d s n),g]
  exact ⟨v,(Held320.samePattern v k
    ((travel d s n).1.2.2.1.trans (March331.travel d s n).1.2.2.1.symm) j).2.1⟩

theorem delayed (p : paid C hr x w s) (e : rings s = (ring 3,ring 1)) (d : Bool) :
    (rings (cut d s 2)).2 = rawAt 1 2 ∧
    (rings (cut d s 2)).1.1 = d ∧
    (remaining C x (path w d 4) ⟨gTwo,Read330.tap 0 false⟩ ↔ d = false) := by
  have a := Two331.event e d
  rw [corresponds d s 2,Read330.guard (stages p d 4).1]
  refine ⟨a.2.2.1,a.2.2.2.1,?_⟩
  have r : signAt (cut d s 4) 0 = signAt (March331.cut d s 4) 0 :=
    congrArg Motion330.seen (congrArg Prod.fst (corresponds d s 4))
  rw [r,a.2.2.2.2]
  cases d <;> decide

end Seeker.Sampled331

namespace Seeker.Cost331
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
open Native331 Wire331
open Split150 (tick feedback)
open APFMark.Wired

theorem own (d : Bool) :
    charge (send d) = {inrE gTwo 0} := by
  classical
  change (APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators (link d))).map (inrE gTwo) ∪ ∅ = _
  have h : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators (link d)) = {0} := by
    ext i
    rw [APFMark.Words.what_a_wire_keeps,Finset.mem_singleton]
    fin_cases i
    · refine ⟨fun _ => rfl,fun _ => ⟨probe,?_⟩⟩
      cases d <;> exact (by decide : false ≠ true)
    · constructor
      · rintro ⟨z,hz⟩
        exact False.elim (hz rfl)
      · intro u
        exact False.elim ((by decide : (1 : Fin 2) ≠ 0) u)
  rw [h,Finset.map_singleton,Finset.union_empty]

theorem launch : charge opening = {inrE gTwo 1} := by
  change keptFrag gTwo gTwo gTwo (feedback 1) ∪ ∅ = _
  rw [Split150.keptFeedback,Finset.union_empty]
  rfl

theorem each (d : Bool) : charge (beat d) = {inrE gTwo 0} := by
  rw [beat,charge_append,charge_append,own]
  have k (i : Fin 2) : charge (Drive330.part i false) = ∅ := by
    change keptFrag gTwo gTwo gTwo (tick i) ∪ ∅ = _
    rw [Split150.keptTick,Finset.union_empty]
  rw [k,k,Finset.union_empty,Finset.union_empty]

end Seeker.Cost331

namespace Seeker.Back331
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
open Native331 March331 After331

theorem fullPrice (d : Bool) (n : ℕ) :
    charge (March331.trace d (n+1)) = {inrE gTwo 1, inrE gTwo 0} := by
  induction n with
  | zero =>
    rw [March331.trace,March331.trace,charge_append,Cost331.launch,Cost331.each,
      Finset.singleton_union]
  | succ n ih =>
    rw [March331.trace,charge_append,ih,Cost331.each]
    exact Finset.union_eq_left.mpr (by simp)

theorem four (z : Signs × Signs) : together^[4] z = z := by
  rcases z with ⟨⟨a,b⟩,⟨c,d⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- From every paid held cut three more copies of the same block
    undo one on all paid futures. This does not classify the block
    as the occupant's own context hold. -/
theorem recover (p : paid C hr x w s) (d : Bool) :
    paid C hr x (replay d w 4) (again d s 4) ∧
    patternOf (again d s 4) = patternOf s ∧
    remaining C x (replay d w 4) = remaining C x w := by
  obtain ⟨a,b,c⟩ := repeats p d 4
  rw [four] at c
  exact ⟨a,c,(Held320.samePattern a p b c).2.1⟩

theorem preserves (p : paid C hr x w s) (q : paid C hr x v t)
    (a b : Bool) :
    patternOf (cut a s 7) = patternOf (cut b t 7) ↔ patternOf s = patternOf t := by
  rw [(transfer p a _ le_rfl).2.2,(transfer q b _ le_rfl).2.2]
  constructor
  · intro h
    calc
      _ = together^[4] (patternOf s) := (four _).symm
      _ = together^[4] (patternOf t) := congrArg (together^[3]) h
      _ = _ := four _
  · exact congrArg together

end Seeker.Back331

namespace Seeker.Inside331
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
open Native331 March331 Motion330 Pulse330 Two331 After331 Sense331

theorem test (p : Persistence307.paid C hr x w s) (j : Fin 18) :
    remaining C x w ⟨gTwo,home j⟩ ↔ Close318.bit s j = true :=
  Close318.test p j

theorem slot (s : Room) : Close318.bit s 11 = (rings s).2.2 1 := rfl

theorem third (e : rings s = (ring 3,ring 1)) :
    rings (cut true s 3) = (ring 3,rawAt 1 3) := by
  rw [Two331.raw e]
  exact Prod.ext (Outcome331.before 3 1 true 3 (by decide)) (Cycle331.source _ _ _ _)

theorem fourth (e : rings s = (ring 3,ring 1)) :
    rings (cut true s 4) = (rawAt 3 1,ring 2) := by
  rw [Two331.raw e]
  exact Prod.ext (Outcome331.afterFire 3 1 true 0)
    ((Cycle331.source _ _ _ _).trans (Sense331.settle 1))

theorem comparison (e : rings s = (ring 3,ring 1)) :
    patternOf (cut true s 3) = patternOf (cut true s 4) := by
  rw [readPair,readPair (cut true s 4),third e,fourth e]
  exact Prod.ext (Eq.trans (show seen (ring 3) = base by rfl) rfl)
    (Eq.trans (show seen (rawAt 1 3) = Cycle326.three by rfl) rfl)

/-- At updates three and four all four displayed signs agree.
    A source gate and the receiver input both distinguish these cuts. -/
theorem intermediate (p : paid C hr x w s) (e : rings s = (ring 3,ring 1)) :
    let a := cut true s 3
    let b := cut true s 4
    patternOf a = patternOf b ∧
    (rings a).1.1 = true ∧ (rings b).1.1 = false ∧
    sense true (rings a).2 ≠ sense true (rings b).2 ∧
    remaining C x (path w true 3) ⟨gTwo,home 11⟩ ∧
    ¬remaining C x (path w true 4) ⟨gTwo,home 11⟩ ∧
    remaining C x (path w true 3) ≠ remaining C x (path w true 4) := by
  intro a b
  have u : remaining C x (path w true 3) ⟨gTwo,home 11⟩ := by
    rw [test (stages p true 3).1,slot,third e]
    rfl
  have v : ¬remaining C x (path w true 4) ⟨gTwo,home 11⟩ := by
    rw [test (stages p true 4).1,slot,fourth e]
    exact (by decide : false ≠ true)
  refine ⟨comparison e,?_,?_,?_,u,v,fun h => v (h ▸ u)⟩
  · rw [show rings a = _ from third e]
    rfl
  · rw [show rings b = _ from fourth e]
    rfl
  · rw [show rings a = _ from third e,show rings b = _ from fourth e]
    exact (by decide : false ≠ true)

theorem signal (e : rings s = (ring 3,ring 1)) :
    (rings (cut false s 2)).2 = (rings (cut true s 2)).2 ∧
    (rings (cut true s 2)).1 = (rings s).1 ∧
    (rings (cut true s 3)).1 = (rings s).1 ∧
    (rings (cut false s 2)).1 ≠ (rings s).1 :=
  ⟨(event e false).2.2.1.trans (event e true).2.2.1.symm,waiting e⟩

end Seeker.Inside331

namespace Seeker.Serial331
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
open Native331 March331 After331 Inside331 Two331
open Pulse330

theorem read11 (q : Persistence307.paid C hr x w s) (h : drawn s)
    (v : remaining C x w ⟨gTwo,home 11⟩) :
    Persistence307.paid C hr x (w.append (home 11)) s := by
  have z := (Inside331.test q 11).mp v
  have ex : Executes step (home 11) s s := by
    unfold home
    rw [Cells151.readIff]
    exact ⟨z,rfl⟩
  exact Meet317.attach q _ s.2 ex h (Cells151.cost (.inr 11))

theorem first (p : paid C hr x w s) (e : rings s = (ring 3,ring 1)) :
    Persistence307.paid C hr x (witness w) (cut true s 3) :=
  read11 (stages p true 3).1 (stages p true 3).2 (intermediate p e).2.2.2.2.1

theorem carry (p : paid C hr x w s) (e : rings s = (ring 3,ring 1)) (n : ℕ) :
    Persistence307.paid C hr x (more w n) (cut true s (3+n)) := by
  induction n with
  | zero => exact first p e
  | succ n ih =>
    obtain ⟨a,b,g,c⟩ := (oneBeat true (cut true s (3+n))).1
    have h := (stages p true (3+n+1)).2
    have z : applyBeat true (cut true s (3+n)) =
        ((cut true s (3+n)).1,(applyBeat true (cut true s (3+n))).2) := Prod.ext g rfl
    rw [z] at a
    rw [more,← Nat.add_assoc,cut,z]
    exact Meet317.attach ih _ _ a h b

theorem readBoth (p : paid C hr x w s) (e : rings s = (ring 3,ring 1)) :
    Persistence307.paid C hr x (witness w) (cut true s 3) ∧
    paid C hr x (serial w) (cut true s 7) ∧
    remaining C x (serial w) = remaining C x (path w false 7) := by
  have a := March331.complete p true 7 le_rfl
  have j := (transfer p true 7 le_rfl).2.2
  have z : patternOf s = (base,Cycle326.two) := by rw [readPair,e]; rfl
  have f : signAt (cut true s 7) 0 = Cycle326.one :=
    congrArg Prod.fst (j.trans (congrArg together z))
  have v : Persistence307.paid C hr x (serial w) (cut true s 7) :=
    Read330.read (carry p e 4) 0 false a.2.2.1.2.1 (by
      change Read330.answer false (signAt (cut true s 7) 0) = true
      rw [f]
      rfl)
  obtain ⟨b,c,_,k⟩ := v
  have r : paid C hr x (serial w) (cut true s 7) := ⟨b,c,a.2.2.1,k⟩
  exact ⟨first p e,r,(Held320.samePattern r a rfl rfl).2.1.trans
    (After331.congruent p true false 7 7 le_rfl le_rfl).2⟩

end Seeker.Serial331

namespace Seeker.Compare331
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
open Native331 March331 Pulse330 Two331 After331 Sense331
open Inside331 (home)
open Read330 (tap)

theorem heldRuns (p : paid C hr x w s) : paidRuns C hr x w s :=
  ⟨fun d n => ⟨(stages p d n).1,(Sampled331.stages p d n).1⟩,
   fun d n h => ⟨transfer p d n h,Sampled331.finalSame p d n h⟩,
   repeats p,allLogs p,Back331.recover p,Back331.fullPrice,Pair331.one⟩

end Seeker.Compare331

namespace Seeker.Respond331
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
open Pair331 Sampled331 Sample331 Motion330 Pulse330 Native331 Sense331

theorem both (d : Bool) (s : Room) :
    rx (pushAt d s) = turnIf (sense d (tx s)) (rx s) ∧
    rx (between d s) = rx (pushAt d s) ∧
    tx (between d s) = advance (tx s) ∧
    rx (lastSample d s) = turnIf (sense d (advance (tx s))) (rx (pushAt d s)) := by
  obtain ⟨a,b⟩ := middle d s
  have c : rx (between d s) = rx (pushAt d s) :=
    a.trans (Sample331.receive d s).symm
  refine ⟨Sample331.receive d s,c,b,?_⟩
  change context89 (pushAt d (between d s)).2 0 = _
  rw [Sample331.receive,b]
  exact congrArg (turnIf _) c

/-- At the second update both receivers sample the same changed source.
    Even the two interior receiver readings before the final tick are fixed. -/
theorem response (e : rings s = (ring 3,ring 1)) (d : Bool) :
    let r := cut d s 1
    rx r = ring 3 ∧ seen (tx r) = Cycle326.two ∧
    rx (pushAt d r) = ring 3 ∧ rx (between d r) = ring 3 ∧
    seen (tx (between d r)) = Cycle326.three ∧
    rx (lastSample d r) = turnIf (!d) (ring 3) := by
  intro r
  have h : rings r = (ring 3,rawAt 1 1) := by
    rw [show rings r = _ from corresponds d s 1, Two331.raw e]
    have t : 1 < timeAt d 1 := by cases d <;> decide
    exact Prod.ext (Outcome331.before 3 1 d 1 t) (Cycle331.source _ _ _ _)
  have i : rx r = ring 3 := congrArg Prod.fst h
  have j : tx r = rawAt 1 1 := congrArg Prod.snd h
  obtain ⟨a,b,c,f⟩ := both d r
  rw [b,c,f,a,i,j]
  cases d <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem delay (e : rings s = (ring 3,ring 1)) :
    let r := cut true s 3
    rx r = ring 3 ∧ seen (tx r) = Cycle326.three ∧
    rx (pushAt true r) = ring 3 ∧ rx (between true r) = ring 3 ∧
    seen (tx (between true r)) = Cycle326.three ∧
    rx (lastSample true r) = trigger (ring 3) := by
  intro r
  have h : rings r = (ring 3,rawAt 1 3) :=
    (corresponds true s 3).trans (Inside331.third e)
  have i : rx r = ring 3 := congrArg Prod.fst h
  have j : tx r = rawAt 1 3 := congrArg Prod.snd h
  obtain ⟨a,b,c,f⟩ := both true r
  rw [b,c,f,a,i,j]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Seeker.Respond331

namespace Seeker.Scope331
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
open Motion330 Pulse330 Sense331
open Interface149 (Phase)

theorem table (p : Phase) (i : Fin 4) :
    seen (rawAt p i.val) ≠ seen (rawAt p (i.val+1)) ↔ i.val+1 = timeAt false p := by
  fin_cases p <;> fin_cases i <;> decide

theorem timing (g : Raw → Bool) (h : active g) (v : visible g) : timed g := by
  intro p
  have fires (i : Fin 4) (c : changes g p i) : i.val+1 = timeAt false p :=
    (table p i).mp (fun e => c (v p _ _ (by omega) (by omega) e))
  intro i
  refine ⟨fires i, fun a => ?_⟩
  obtain ⟨j,k⟩ := h p
  have r := fires j k
  exact (show j = i by omega) ▸ k

theorem fixed (d : Bool) (p : Phase) (i : Fin 4) :
    changes (sense d) p i ↔ i.val+1 = timeAt d p := by
  have e := fireTable d p i
  rw [fire] at e
  have k : (rawAt p (i.val+1)) = advance (rawAt p i.val) :=
    Function.iterate_succ_apply' _ _ _
  rw [changes,k,← bne_iff_ne,e,decide_eq_true_eq]

theorem honest (d : Bool) : active (sense d) := by
  intro p
  have ex : ∃ i : Fin 4, i.val+1 = timeAt d p := by
    cases d <;> fin_cases p <;> decide
  obtain ⟨i,h⟩ := ex
  exact ⟨i,(fixed d p i).mpr h⟩

theorem divide : visible (sense false) ∧ timed (sense false) ∧
    ¬timed (sense true) ∧ ¬visible (sense true) := by
  have v : visible (sense false) := by
    intro p n m _ _ e
    exact congrArg (fun z : Signs => z.1 != z.2) e
  have h : ¬timed (sense true) := fun t =>
    (by decide : ¬ ((1 : ℕ)+1 = timeAt true 1))
      ((fixed true 1 1).mp ((t 1 1).mpr rfl))
  exact ⟨v,timing _ (honest _) v,h,fun k => h (timing _ (honest _) k)⟩

end Seeker.Scope331

namespace Seeker.Boundary331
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
open Motion330 Pulse330 Sense331 Scope331
open Interface149 (Phase)

theorem shapes (p : Phase) (n : ℕ) (h : n ≤ 4) :
    seen (rawAt p n) =
    if n < timeAt false p then seen (ring p) else spin (seen (ring p)) := by
  cases n with
  | zero =>
    rw [if_pos (show 0 < timeAt false p from (Outcome331.bound p false).1)]
    rfl
  | succ n => exact firstSign p ⟨n,by omega⟩

theorem interval (g : Raw → Bool) (t : timed g) (p : Phase)
    (n m : ℕ) (h : n ≤ m) (u : m ≤ 4)
    (v : seen (rawAt p n) = seen (rawAt p m)) :
    g (rawAt p n) = g (rawAt p m) := by
  have range : m < timeAt false p ∨ timeAt false p ≤ n := by
    by_contra! k
    rw [shapes p n (by omega),shapes p m u,if_pos k.2,if_neg (not_lt.mpr k.1)] at v
    exact Impulse330.nontrivial _ v.symm
  clear v
  induction m with
  | zero => rw [show n = 0 by omega]
  | succ m ih =>
    by_cases eq : n = m+1
    · rw [eq]
    refine (ih (by omega) (by omega) (by omega)).trans ?_
    by_contra bad
    have s := (t p ⟨m,by omega⟩).mp bad
    change m+1 = timeAt false p at s
    omega

/-- An exact structural restriction for fixed levels that react.
    It only concerns equal snapshots inside each offered path. -/
theorem exactTiming (g : Raw → Bool) (a : active g) :
    timed g ↔ visible g := by
  refine ⟨fun h p n m l k v => ?_, timing g a⟩
  rcases le_total n m with f|f
  · exact interval _ h _ _ _ f k v
  · exact (interval _ h _ _ _ f l v.symm).symm

theorem contrast :
    (∀ d, active (sense d)) ∧
    (∀ r, held r → sense false r = sense true r) ∧
    timed (sense false) ∧ ¬timed (sense true) := by
  refine ⟨honest,fun r h => ?_,divide.2.1,divide.2.2.1⟩
  exact ((atRest _ h).2.2 false).1.trans ((atRest _ h).2.2 true).1.symm

end Seeker.Boundary331
