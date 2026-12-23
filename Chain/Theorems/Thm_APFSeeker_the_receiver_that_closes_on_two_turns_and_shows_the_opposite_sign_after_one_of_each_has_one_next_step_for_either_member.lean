/-
name: APFSeeker_the_receiver_that_closes_on_two_turns_and_shows_the_opposite_sign_after_one_of_each_has_one_next_step_for_either_member
title: The receiver that closes on two turns and shows the opposite sign after one of each has one next step for either member
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 341 of the packet 350 to 353 (251 sources), Closet seeker/341/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 1. Read the returned sign as two bits. One alternates with every command. The other says whether two commands went to the opposite sign or came home.
 2. From rest, two runs settle the law: if the beat closes in both and the mixed run shows the opposite sign, then either member takes each answer to
    the same next one, and the answers are the product's.
 3. The reflected receiver keeps the beat and goes the other way. Its two commands take different numbers of elementary turns, so sampling after
    each command hides the middle steps.
 Sources, in order: Clock341, Law341, Trace341, Mixed341, Result341.
note: Said of the original two-ring occupant and its alignment (actualJointTwo, alignTwo), or of the finite inputs named. Rows 4020 and 4021 have what that occupant does not meet; so these stand as calculations on it. That the counted joint must do such a test is not claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S341_TheReturnedSignAsABeatAndASide
import Theorems.Thm_APFSeeker_after_a_turn_of_each_member_the_shared_receiver_returns_the_opposite_sign_and_the_reflected_one_the_starting_sign_by_a_paid_read
import Theorems.Thm_APFSeeker_one_returned_answer_that_drives_the_same_ring_round_through_either_place_needs_the_shared_turn_and_the_plain_contact_fails_the_second_place
import Theorems.Thm_APFSeeker_for_two_rings_loaded_before_delivery_one_ordinary_step_of_the_resting_answer_that_is_again_an_answer_gives_the_product_classes
import Theorems.Thm_APFSeeker_six_return_checks_leave_one_additive_reading_of_two_held_rings_and_it_is_the_product_on_one_original_word_that_meets_all_sixteen_pairs
import Definitions.Def_APFSeeker_S321_TheFourReferencesTheCancellationPanelAndTheAnswersOfOneHeldPair
import Theorems.Thm_APFSeeker_a_receiver_that_keeps_all_eight_raw_joints_passes_the_full_service_and_every_renewal_and_the_old_copy_keeps_at_most_four_of_them
import Definitions.Def_APFSeeker_S319_TheWiresThatWriteTheProductOrTheConjugateBeforeTheCopyAndTheRenewedService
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
namespace Seeker.Contact326
end Seeker.Contact326
namespace Seeker.Cut339
end Seeker.Cut339
namespace Seeker.Cycle326
end Seeker.Cycle326
namespace Seeker.Flag321
end Seeker.Flag321
namespace Seeker.Moments340
end Seeker.Moments340
namespace Seeker.Moves339
end Seeker.Moves339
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
namespace Seeker.Trace341
end Seeker.Trace341
namespace Seeker.Whole335
end Seeker.Whole335

namespace Seeker.Clock341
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
open Spread340 Cut339 Moments340

theorem decode (z : Signs) : unpack (dial z) z.2 = z := by
  rcases z with ⟨p,m⟩
  cases p <;> cases m <;> rfl

theorem sameSign {z u : Signs} (p : dial z = dial u) (m : z.2 = u.2) : z = u := by
  calc
    z = unpack (dial z) z.2 := (decode z).symm
    _ = unpack (dial u) u.2 := by rw [p,m]
    _ = u := decode u

/-- Elementary forward knock, in the two coordinates of the returned sign. -/
theorem oneTurn (z : Signs) :
    dial (spin z) = !dial z ∧ (spin z).2 = xor (dial z) z.2 ∧
    dial (spin (spin z)) = dial z ∧ (spin (spin z)).2 = !z.2 := by
  rcases z with ⟨p,m⟩
  cases p <;> cases m <;> decide

theorem visible (a : Pattern) :
    dial (panelCode true a) = dial (panelCode false a) := by
  rcases a with ⟨⟨g,h⟩,m,n⟩
  cases g <;> cases h <;> cases m <;> cases n <;> decide

theorem actualStep (c : Bool) :
    ticks (panelCode c) ∧
    ∀ a i, (panelCode c (move (member i) a)).2 =
      xor (xor (dial (panelCode c a)) (panelCode c a).2) ((!c) && (!i)) := by
  constructor <;> intro a i <;> rcases a with ⟨⟨g,h⟩,m,n⟩ <;>
    cases c <;> cases i <;> cases g <;> cases h <;> cases m <;> cases n <;> decide

theorem oneStepCode (a : Pattern) (i : Bool) :
    panelCode true (move (member i) a) = spin (panelCode true a) := by
  rcases a with ⟨⟨g,h⟩,m,n⟩
  cases i <;> cases g <;> cases h <;> cases m <;> cases n <;> decide

theorem test (c : Bool) : internal (panelCode c) ↔ c = true := by
  constructor
  · rintro ⟨F,h⟩
    have e := (h home true).trans (h home false).symm
    cases c
    · exact False.elim (by revert e; decide)
    · rfl
  · rintro rfl
    refine ⟨xor,fun a i => ?_⟩
    rw [oneStepCode]
    exact (oneTurn _).2.1

end Seeker.Clock341

namespace Seeker.Law341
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
open Spread340 Cut339 Moments340 Clock341
variable {Q : Pattern → Signs}

/-- No stability or common direction hypothesis. Equality is propagated by
    the same two-coordinate transition at the receiver. -/
theorem common (t : ticks Q) (h : internal Q) (a d : Pattern) (e : Q a = Q d)
    (i j : Bool) : Q (move (member i) a) = Q (move (member j) d) := by
  obtain ⟨F,f⟩ := h
  apply sameSign
  · rw [t,t,e]
  · rw [f,f,e]

theorem fromClock (t : ticks Q) (g : Q (right (right home)) ≠ Q home)
    (h : internal Q) : exactClasses Q := by
  have st : stable Q := fun a d e =>
    ⟨common t h a d e true true,common t h a d e false false⟩
  exact (exactIff st g).mpr (common t h home home rfl true false)

/-- At equal readings, either member has the same next value.
    This direction uses only the answer classes. -/
theorem next (r : exactClasses Q) (a d : Pattern) (e : Q a = Q d)
    (i j : Bool) : Q (move (member i) a) = Q (move (member j) d) := by
  have eq : panelCode true a = panelCode true d :=
    (Six335.exactly _ Six335.live a d).mpr ((r a d).mp e)
  apply (r _ _).mpr
  apply (Six335.exactly _ Six335.live _ _).mp
  change panelCode true (move (member i) a) = panelCode true (move (member j) d)
  rw [oneStepCode,oneStepCode,eq]

/-- A function on the reachable clock states, arbitrarily extended off them. -/
theorem reconstruct (r : exactClasses Q) : internal Q := by
  classical
  let F := fun p m => if h : ∃ a, Q a = unpack p m then (Q (left h.choose)).2 else false
  refine ⟨F,fun a i => ?_⟩
  have h : ∃ d, Q d = unpack (dial (Q a)) (Q a).2 := ⟨a,(Clock341.decode _).symm⟩
  unfold F
  rw [dif_pos h]
  exact congrArg Prod.snd (next r a h.choose (h.choose_spec.trans (decode _)).symm i true)

theorem clockIff (t : ticks Q) (g : Q (right (right home)) ≠ Q home) :
    internal Q ↔ exactClasses Q := ⟨fromClock t g,reconstruct⟩

theorem paidIff {Y : Type*} {R : Pattern → Y} (t : ticks Q)
    (g : R (right (right home)) ≠ R home)
    (complete : ∀ a d, R a = R d ↔ Q a = Q d) :
    internal Q ↔ exactClasses R := by
  have k : Q (right (right home)) ≠ Q home := fun e => g ((complete _ _).mpr e)
  rw [clockIff t k]
  exact ⟨fun r a d => (complete a d).trans (r a d),
    fun r a d => (complete a d).symm.trans (r a d)⟩

end Seeker.Law341

namespace Seeker.Trace341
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
open Cut339 Moments340

theorem run (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (c : Bool) (a : Pattern) (ls : List Bool) :
    reached C hr x w s c a ls := by
  induction ls using List.reverseRecOn with
  | nil =>
    obtain ⟨m,g,e⟩ := Cut339.finish p f b c a
    exact ⟨_,m,g,e,rfl⟩
  | append_singleton ls i ih =>
    obtain ⟨t,q,g,k,_⟩ := ih
    obtain ⟨y,z,h,u⟩ := later q c (member i)
    have j := h.trans g
    have ey : patternOf y = image c (move (member i) (visited a ls)) :=
      u.trans ((congrArg (carry c (member i)) k).trans (transport c (member i) (visited a ls)).symm)
    obtain ⟨o,og,oe⟩ := Cut339.finish p f b c (move (member i) (visited a ls))
    have r := (Held320.samePattern z o (j.trans og.symm) (ey.trans oe.symm)).2.1
    unfold reached history visited
    rw [List.foldl_append,List.foldl_append]
    exact ⟨y,z,j,ey,r⟩

end Seeker.Trace341

namespace Seeker.Mixed341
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
open Spread340 Cut339 Moments340 Clock341

theorem opposite {u v z : Signs} (a : crossed u v) (b : crossed u z) :
    v = z := by
  apply sameSign (a.1.trans b.1.symm)
  have m := a.2
  have n := b.2
  cases h : u.2 <;> cases j : v.2 <;> cases k : z.2 <;> simp_all

/-- Cancellation of a common subsequent turn uses the order-four input
    and forward stability. No inverse capture word is assumed. -/
theorem cancelRight {Y : Type*} {Q : Pattern → Y} (st : stable Q)
    (e : Q (right (left home)) = Q (right (right home))) :
    Q (left home) = Q (right home) := by
  have a := (st _ _ e).2
  have b := (st _ _ a).2
  exact (st _ _ b).2

/-- Only two experiments from idle. No direction, successor function
    or global clock law is assumed. -/
theorem twoRuns {Q : Pattern → Signs} (st : stable Q)
    (same : crossed (Q home) (Q (right (right home)))) :
    exactClasses Q ↔ crossed (Q home) (Q (right (left home))) := by
  have g : Q (right (right home)) ≠ Q home := fun e => same.2 (congrArg Prod.snd e)
  rw [exactIff st g]
  constructor
  · intro h
    rwa [(st _ _ h).2]
  · intro h
    exact cancelRight st (opposite h same)

/-- If the ordinary beat has closed in both runs, only the second bit
    of the mixed comparison remains. -/
theorem testBit {Q : Pattern → Signs} (st : stable Q)
    (same : crossed (Q home) (Q (right (right home))))
    (tick : dial (Q (right (left home))) = dial (Q home)) :
    exactClasses Q ↔ (Q (right (left home))).2 ≠ (Q home).2 :=
  (twoRuns st same).trans ⟨fun h => h.2,fun h => ⟨tick,h⟩⟩

theorem observed (c : Bool) :
    crossed (panelCode c home) (panelCode c (right (right home))) ∧
    dial (panelCode c (right (left home))) = dial (panelCode c home) ∧
    panelCode c home = (false,false) ∧ panelCode c (left home) = (true,false) ∧
    panelCode c (right (left home)) = (c,c) := by
  unfold crossed
  cases c <;> decide

end Seeker.Mixed341

namespace Seeker.Result341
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
open Spread340 Cut339 Moments340 Clock341 Trace341
open Seeker.Fifth321 (oldBit)

theorem read (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (c : Bool) (a : Pattern) (ls : List Bool) : signal C hr x w s c a ls := by
  obtain ⟨t,u,g,e,h⟩ := Trace341.run p f b c a ls
  have z : signAt t 1 = panelCode c (visited a ls) := congrArg Prod.snd e
  obtain ⟨k,l⟩ := Serial326.actualRead u
  rw [z] at k l
  exact ⟨t,u,g,z,h,k,l⟩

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
  obtain ⟨a,d,g,t,wr,cl,keep,task,first,extra,s,p,e,l,r,k⟩ := Result340.named C hc b
  refine ⟨a,d,g,t,wr,cl,keep,task,first,extra,s,p,e,l,r,k,fun _ _ => visible _,fun c => ?_⟩
  have eq (u v : Pattern) := (Cut339.full p l r c u v).1.trans (Cut339.full p l r c u v).2
  have j := (actualStep c).1
  have m := Law341.paidIff j (Apply340.premises p l r c).2.2 eq
  obtain ⟨_,_,_,_,_,z,_⟩ := read p l r c home [true,false]
  change _ ↔ (panelCode c (right (left home))).2 = true at z
  rw [(Mixed341.observed c).2.2.2.2] at z
  exact ⟨j,eq,m,m.symm.trans ((Clock341.test c).trans z.symm),z,read p l r c⟩

end Seeker.Result341
