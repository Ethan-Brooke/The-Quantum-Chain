/-
name: APFSeeker_one_returned_answer_that_drives_the_same_ring_round_through_either_place_needs_the_shared_turn_and_the_plain_contact_fails_the_second_place
title: One returned answer that drives the same ring round through either place needs the shared turn, and the plain contact fails the second place
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 326 of the packet 350 to 353 (251 sources), Closet seeker/326/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 1. Let one returned answer be handed back at either of two places, with one rule for both, and ask that the ring come home after four uses and
    not after two. Then a turn of either member gives the same answer. With answers that stay equal under knocks this gives the product classes,
    and the converse holds.
 2. The contact with the exchange passes both places on one original trial at three keys. The plain contact passes the first place only, and no
    recoding of its answers mends it.
 3. With two rules, one for each place, the plain contact can copy the result at the same price. So the one rule is what the test rests on.
 Sources, in order: Cycle326, Contact326, Run326, Binding326, Serial326, Result326, Control326.
note: Said of the original two-ring occupant and its alignment (actualJointTwo, alignTwo), or of the finite inputs named. Rows 4020 and 4021 have what that occupant does not meet; so these stand as calculations on it. That the counted joint must do such a test is not claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S326_AReturnedAnswerHandedBackAtEitherPlaceAndTheTwoContacts
import Theorems.Thm_APFSeeker_which_of_four_fixed_references_cancels_the_held_pair_fixes_the_shared_turn_for_a_receiver_that_answers_by_one_held_pair
import Theorems.Thm_APFSeeker_a_receiver_that_keeps_all_eight_raw_joints_passes_the_full_service_and_every_renewal_and_the_old_copy_keeps_at_most_four_of_them
import Theorems.Thm_APFSeeker_one_fixed_wire_before_the_copy_keeps_the_product_through_it_and_another_that_keeps_the_conjugate_passes_the_same_three_endings_and_every_renewal
import Theorems.Thm_APFSeeker_a_detectable_simultaneous_turn_and_any_loss_force_both_the_product_and_the_shared_turn
import Theorems.Thm_APFSeeker_a_loss_and_two_surviving_distinctions_force_the_product_even_for_arbitrary_answers
import Theorems.Thm_APFSeeker_each_step_of_the_mark_meeting_preserves_the_carried_task_and_the_complete_three_key_bill
import Theorems.Thm_APFSeeker_one_full_B06_service_yields_the_certain_control_and_an_exact_boundary_on_the_later_reading
import Theorems.Thm_APFSeeker_the_eight_paid_histories_obey_the_knock_condition_for_every_choice_of_the_last_wire

set_option autoImplicit false

namespace Astra.Apparatus316
end Astra.Apparatus316
namespace Astra.RecordRefinement316
end Astra.RecordRefinement316
namespace Seeker.Binding326
end Seeker.Binding326
namespace Seeker.Contact326
end Seeker.Contact326
namespace Seeker.Cycle326
end Seeker.Cycle326
namespace Seeker.Run326
end Seeker.Run326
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
namespace Seeker.Serial326
end Seeker.Serial326

namespace Seeker.Cycle326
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

theorem six (f : Signs → Signs) (h : fourAt f) :
    f base = nextFrom (f one) (f three) ∧ f base ≠ f two ∧ f one ≠ f three := by
  have t : f = tab (f base) (f one) (f two) (f three) := by
    funext s
    rcases s with ⟨x,y⟩
    cases x <;> cases y <;> rfl
  rw [t] at h
  generalize f base = a, f one = b, f two = c, f three = d at *
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  rcases c with ⟨m,n⟩
  rcases d with ⟨p,q⟩
  revert h
  unfold fourAt
  cases i <;> cases j <;> cases k <;> cases l <;>
    cases m <;> cases n <;> cases p <;> cases q <;> decide

theorem literalPair (left : Bool) (a : Signs) :
    point (slot left a) = array (inputs left a) := by
  rcases a with ⟨i,j⟩
  cases left <;> cases i <;> cases j <;> decide

/-- No additivity, first turn law, stability or individual answer in the premises. -/
theorem localTurn (r : Index → Signs) (h : ∀ side, fourAt (r ∘ slot side)) :
    r firstStep = r secondStep ∧
    r firstStep ≠ r (firstStep + halfStep) ∧ r togetherStep ≠ r hiddenStep := by
  have a := six _ (h false)
  have b := six _ (h true)
  exact ⟨a.1.trans b.1.symm,a.2⟩

/-- Extend the single comparison by the existing stability of ties under knocks. -/
theorem globalTurn (r : Index → Signs) (st : stableAnswers r)
    (h : ∀ side, fourAt (r ∘ slot side)) :
    (∀ g k, r g = r k ↔ productReading (point g) = productReading (point k)) ∧
    Turn321.shared r := by
  obtain ⟨eq,hf,ht⟩ := localTurn r h
  have avoid : r 0 ≠ r togetherStep := by
    intro d
    have j := shift st d secondStep
    rw [zero_add,show togetherStep + secondStep = firstStep + halfStep by decide] at j
    exact hf (eq.trans j)
  have keep : r 0 ≠ r halfStep := by
    intro d
    have j := shift st d togetherStep
    rw [zero_add,show halfStep + togetherStep = hiddenStep by decide] at j
    exact ht j
  have e := (signIff st).mpr ⟨fun inj =>
    (by decide : firstStep ≠ secondStep) (inj eq),avoid,keep⟩
  exact ⟨e,Turn321.shifts fun i j => (e i j).trans (products i j)⟩

end Seeker.Cycle326

namespace Seeker.Contact326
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

theorem back (s : Room) (j : Fin 18) :
    value ((closeAt s).2.2 j) = Keep233.cell (quiet (patternOf s)) j :=
  Decode321.lookup s false (fun k => Keep233.cell k j)

theorem closePaid (p : paid C hr x w s) :
    paid C hr x (closing w) (closeAt s) ∧
    (closeAt s).1 = s.1 ∧ patternOf (closeAt s) = (base,quiet (patternOf s)) := by
  have e := applyWire (Flag321.liveMark p false) returnLead (fun _ => rfl)
  have h := (Keep233.content _ _ (back s)).1
  have ok : paid C hr x (closing w) (closeAt s) :=
    ⟨e.1,e.2.1,⟨e.2.2.1,fun _ => rfl,h⟩,e.2.2.2⟩
  refine ⟨ok,rfl,?_⟩
  obtain ⟨a,b⟩ := Keep233.layout _ _ (back s)
  have readK (k : Signs) : ((stencil k).2 3,(stencil k).2 7) = k := by
    rcases k with ⟨i,j⟩
    cases i <;> cases j <;> rfl
  refine Prod.ext ?_ ?_
  · change signAt (closeAt s) 0 = base
    rw [signAt,a]
    rfl
  · change signAt (closeAt s) 1 = quiet (patternOf s)
    rw [signAt,b,readK]

theorem exchangePaid (p : paid C hr x w s) :
    paid C hr x (w.append Frame194.exchangeWord) (exchangeRoom s) := by
  have own : drawn (exchangeRoom s) := p.2.2.1.2.1
  refine appendPaid p _ (Frame194.exchangeRuns _) ⟨taskWith C hr s _ p.2.2.1.1 own,
    own,?_⟩ Frame194.exchangeCost
  intro j
  fin_cases j
  · change held (context89 (exchangeRoom s).2 0)
    rw [(swapCtx s).1]
    exact p.2.2.1.2.2 1
  · change held (context89 (exchangeRoom s).2 1)
    rw [(swapCtx s).2]
    exact p.2.2.1.2.2 0

theorem presentPaid (p : paid C hr x w s) (e : signAt s 0 = base) (left : Bool) :
    paid C hr x (present left w) (presented left s) ∧
    (presented left s).1 = s.1 ∧
    patternOf (presented left s) = offeredPair left (signAt s 1) := by
  have a := signTurn s p.2.2.1.2.2 0
  rw [e] at a
  have b := signOther s 0 1 (by decide)
  cases left
  · exact ⟨turnPaid p 0,rfl,Prod.ext a b⟩
  · refine ⟨exchangePaid (turnPaid p 0),rfl,?_⟩
    change patternOf (exchangeRoom (after 0 s)) = (signAt s 1,spin base)
    have sw : patternOf (exchangeRoom (after 0 s)) =
        (signAt (after 0 s) 1,signAt (after 0 s) 0) := by
      simp only [patternOf,signAt,(swapCtx _).1,(swapCtx _).2]
    exact sw.trans (Prod.ext b a)

theorem contactPaid (p : paid C hr x w s) (crossed : Bool) :
    paid C hr x (prepare crossed w) (contact crossed s) ∧
    (contact crossed s).1 = s.1 ∧
    quiet (patternOf (contact crossed s)) = panelCode crossed (patternOf s) := by
  cases crossed
  · exact ⟨p,rfl,rfl⟩
  · exact ⟨Other319.enter p,rfl,congrArg quiet (reversed s)⟩

/-- Equality of this returned sign is exactly equality of full paid futures
    for the same grid and book. -/
theorem noHidden (p : paid C hr x w s) (q : paid C hr x v t) (g : s.1 = t.1) :
    remaining C x (closing w) = remaining C x (closing v) ↔
      quiet (patternOf s) = quiet (patternOf t) := by
  have a := closePaid p
  have b := closePaid q
  constructor
  · intro h
    have e := Serial319.keepSigns a.1 b.1 h
    exact (congrArg Prod.snd a.2.2).symm.trans (e.trans (congrArg Prod.snd b.2.2))
  intro h
  have agree : ReturnTest.agrees (closeAt s) (closeAt t) :=
    ⟨g,fun _ => rfl,fun j => (back s j).trans ((congrArg (fun a => Keep233.cell a j) h).trans (back t j).symm)⟩
  exact samePaid a.1 b.1 (ReturnTest.agree_gives_same_profile C _ _ agree)

end Seeker.Contact326

namespace Seeker.Run326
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
open Cycle326 Contact326

theorem once (p : paid C hr x w s) (e : signAt s 0 = base) (c l : Bool) :
    paid C hr x (leg c l w) (nextRoom c l s) ∧
    (nextRoom c l s).1 = s.1 ∧
    patternOf (nextRoom c l s) = (base,drive c l (signAt s 1)) := by
  obtain ⟨a,g,d⟩ := presentPaid p e l
  obtain ⟨q,j,k⟩ := contactPaid a c
  obtain ⟨t,f,u⟩ := closePaid q
  rw [d] at k
  exact ⟨t,f.trans (j.trans g),u.trans (congrArg (fun b => (base,b)) k)⟩

theorem rounds (p : paid C hr x w s) (e : signAt s 0 = base) (c l : Bool) (n : ℕ) :
    paid C hr x (path c l n w) (atRound c l n s) ∧
    (atRound c l n s).1 = s.1 ∧
    patternOf (atRound c l n s) = (base,(drive c l)^[n] (signAt s 1)) := by
  induction n with
  | zero => exact ⟨p,rfl,Prod.ext e rfl⟩
  | succ n ih =>
    obtain ⟨a,g,d⟩ := ih
    have f : signAt (atRound c l n s) 0 = base := congrArg Prod.fst d
    have b : signAt (atRound c l n s) 1 = (drive c l)^[n] (signAt s 1) := congrArg Prod.snd d
    obtain ⟨t,j,k⟩ := once a f c l
    rw [b,← Function.iterate_succ_apply' (drive c l) n (signAt s 1)] at k
    have xw : path c l (n+1) w = leg c l (path c l n w) := Function.iterate_succ_apply' _ _ _
    have xs : atRound c l (n+1) s = nextRoom c l (atRound c l n s) :=
      Function.iterate_succ_apply' _ _ _
    rw [xw,xs]
    exact ⟨t,j.trans g,k⟩

theorem profile (p : paid C hr x w s) (e : signAt s 0 = base) (c l : Bool) (n : ℕ) :
    remaining C x (path c l n w) = remaining C x w ↔
    (drive c l)^[n] (signAt s 1) = signAt s 1 := by
  obtain ⟨a,g,d⟩ := rounds p e c l n
  constructor
  · intro h
    exact (congrArg Prod.snd d).symm.trans (Serial319.keepSigns a p h)
  · intro h
    rw [h] at d
    exact (Held320.samePattern a p g (d.trans (Prod.ext e.symm rfl))).2.1

theorem alone (p : paid C hr x w s) (n : ℕ) :
    paid C hr x (straight n w) ((after 1)^[n] s) ∧
    ((after 1)^[n] s).1 = s.1 ∧
    patternOf ((after 1)^[n] s) = (signAt s 0,spin^[n] (signAt s 1)) := by
  induction n with
  | zero => exact ⟨p,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,g,d⟩ := ih
    have k : straight (n+1) w = (straight n w).append (nativeWord 1) :=
      Function.iterate_succ_apply' _ _ _
    rw [k,Function.iterate_succ_apply',Function.iterate_succ_apply']
    refine ⟨turnPaid a 1,g,Prod.ext ?_ ?_⟩
    · exact (signOther _ 1 0 (by decide)).trans (congrArg Prod.fst d)
    · exact (signTurn _ a.2.2.1.2.2 1).trans (congrArg spin (congrArg Prod.snd d))

theorem transfer (p : paid C hr x w s) (e : signAt s 0 = base) (l : Bool) (n : ℕ) :
    remaining C x (path true l n w) = remaining C x (straight n w) := by
  obtain ⟨a,g,d⟩ := rounds p e true l n
  obtain ⟨b,j,k⟩ := alone p n
  have law : drive true l = spin := by
    funext u
    rcases u with ⟨i,v⟩
    cases l <;> cases i <;> cases v <;> decide
  rw [law] at d
  rw [e] at k
  exact (Held320.samePattern a b (g.trans j.symm) (d.trans k.symm)).2.1

theorem timing (p : paid C hr x w s) (e : signAt s 0 = base) (f : signAt s 1 = base)
    (c l : Bool) :
    remaining C x (path c l 4 w) = remaining C x w ∧
    (remaining C x (path c l 2 w) = remaining C x w ↔ c = false ∧ l = false) := by
  rw [profile p e c l 4,profile p e c l 2,f]
  cases c <;> cases l <;> decide

end Seeker.Run326

namespace Seeker.Binding326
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
open Cycle326 Run326 Contact326

theorem readCode (k : Signs) : bits (decode k) = k := by
  rcases k with ⟨i,j⟩
  cases i <;> cases j <;> decide

theorem sectionCode (i : Index) : decode (label true i) = productReading (point i) := by
  rcases i with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> decide

theorem slotCode (c l : Bool) : label c ∘ slot l = drive c l := by
  funext a
  rcases a with ⟨i,j⟩
  cases c <;> cases l <;> cases i <;> cases j <;> decide

theorem exactDrive (l : Bool) : label true ∘ slot l = spin := by
  rw [slotCode]
  funext a
  rcases a with ⟨i,j⟩
  cases l <;> cases i <;> cases j <;> decide

variable {V : Type*}

theorem fullIff (R : Index → V) (st : stableAnswers R) :
    reuse R ↔ ∀ i j, R i = R j ↔ productReading (point i) = productReading (point j) := by
  constructor
  · rintro ⟨r,h,t⟩
    have sr : stableAnswers r := by
      intro a b e
      have f := st a b ((h a b).mpr e)
      exact ⟨(h _ _).mp f.1,(h _ _).mp f.2⟩
    exact fun i j => (h i j).trans ((globalTurn r sr t).1 i j)
  · intro h
    refine ⟨label true,?_,?_⟩
    · intro i j
      rw [h]
      constructor
      · intro e
        exact congrArg bits e
      · intro e
        rw [← sectionCode i,← sectionCode j,e]
    · intro l
      rw [exactDrive]
      unfold fourAt
      decide

/-- Even arbitrary further loss on the relative classes cannot support both cycles.
    No stability, injectivity, numerical decoding or calibration is needed here. -/
theorem plainCannot (r : Index → Signs)
    (via : ∀ i j, label false i = label false j → r i = r j) :
    ¬ ∀ l, fourAt (r ∘ slot l) := by
  intro h
  obtain ⟨eq,d,_⟩ := localTurn r h
  exact d (eq.trans (via secondStep (firstStep + halfStep) (by decide)))

theorem onActual (c : Bool) (i : Index) (a : joint s.2 = point i) :
    quiet (patternOf (contact c s)) = label c i := by
  cases c
  · change quiet (patternOf s) = bits (Other319.quarter (conjReading (point i)))
    rw [Cancel321.opposite,← a,← Other319.rotateConjugate,← correct,readCode]
  · change quiet (patternOf (Other319.mirror s)) = bits (productReading (point i))
    rw [Cancel321.product,← a]
    change code s = bits (reading s)
    rw [← correct,readCode]

theorem actual (hc : 1 ≤ C) (p : paid C hr x w s)
    (a : signAt s 0 = base) (b : signAt s 1 = base) (c : Bool) (i : Index) :
    let u := Contact326.prepare c (lane w s i)
    let z := contact c (arrived s i)
    paid C hr x (closing u) (closeAt z) ∧
    patternOf (closeAt z) = (base,label c i) ∧
    ∀ j, recorded C x w s c i = recorded C x w s c j ↔ label c i = label c j := by
  intro u z
  have f := inputRuns hc p a b
  have q := contactPaid (f i).1 c
  have t := closePaid q.1
  refine ⟨t.1,t.2.2.trans (congrArg (fun y => (base,y)) (onActual c i (f i).2.2)),?_⟩
  intro j
  have k := contactPaid (f j).1 c
  have g := (q.2.1.trans (f i).2.1).trans (k.2.1.trans (f j).2.1).symm
  have h := noHidden q.1 k.1 g
  rw [onActual c i (f i).2.2,onActual c j (f j).2.2] at h
  exact h

theorem selected (hc : 1 ≤ C) (p : paid C hr x w s)
    (a : signAt s 0 = base) (b : signAt s 1 = base) (c : Bool) :
    reuse (recorded C x w s c) ↔ c = true := by
  have h := actual hc p a b c
  constructor
  · rintro ⟨r,f,t⟩
    cases c
    · exact False.elim (plainCannot r (fun i j eq => (f i j).mp (((h i).2.2 j).mpr eq)) t)
    · rfl
  · intro e
    subst c
    refine ⟨label true,fun i => (h i).2.2,?_⟩
    intro l
    rw [exactDrive]
    unfold fourAt
    decide

end Seeker.Binding326

namespace Seeker.Serial326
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
open Cycle326 Run326 Binding326
open Seeker.Fifth321 (oldBit)

theorem actualRead (p : paid C hr x w s) :
    (remaining C x w ⟨gTwo,oldBit⟩ ↔ (signAt s 1).2 = true) ∧
    ((signAt s 1).2 = true → paid C hr x (w.append oldBit) s) := by
  have test (z : Room) : Executes step oldBit s z ↔ (signAt s 1).2 = true ∧ z = s := by
    unfold oldBit
    rw [Cells151.readIff]
    rfl
  have yes (e : (signAt s 1).2 = true) : paid C hr x (w.append oldBit) s :=
    appendPaid p _ ((test s).mpr ⟨e,rfl⟩) p.2.2.1 (Cells151.cost (.inr 17))
  refine ⟨⟨?_,fun e => (yes e).2.1⟩,yes⟩
  intro h
  obtain ⟨⟨z,f⟩,_⟩ := (p.2.2.2.2.2 oldBit).mp h
  exact ((test z).mp f).1

/-- A successful read halfway through a lap. The first slot passes under
    either contact. The second passes exactly with the exchanged contact. -/
theorem lapPaid (p : paid C hr x w s) (a : signAt s 0 = base) (b : signAt s 1 = base)
    (c l : Bool) :
    let u := path c l 2 w
    let z := atRound c l 2 s
    let y := finishLap c l s
    paid C hr x u z ∧ (remaining C x u ⟨gTwo,oldBit⟩ ↔ c = true ∨ l = true) ∧
    (c = true ∨ l = true →
      paid C hr x (halfRead c l w) z ∧ paid C hr x (lap c l w) y ∧
      y.1 = s.1 ∧ patternOf y = patternOf s ∧
      remaining C x (lap c l w) = remaining C x w) := by
  intro u z y
  obtain ⟨h,g,e⟩ := rounds p a c l 2
  have mid : signAt z 1 = (drive c l)^[2] base := by
    rw [b] at e
    exact congrArg Prod.snd e
  have bit : (signAt z 1).2 = true ↔ c = true ∨ l = true := by
    rw [mid]
    cases c <;> cases l <;> decide
  refine ⟨h,(actualRead h).1.trans bit,?_⟩
  intro ok
  have read := (actualRead h).2 (bit.mpr ok)
  obtain ⟨t,j,d⟩ := rounds read (congrArg Prod.fst e) c l 2
  have yz : patternOf y = patternOf s := by
    change patternOf y = (signAt s 0,signAt s 1)
    change patternOf y = (base,(drive c l)^[2] (signAt z 1)) at d
    rw [a,b,d,mid]
    cases c <;> cases l <;> decide
  exact ⟨read,t,j.trans g,yz,(Held320.samePattern t p (j.trans g) yz).2.1⟩

theorem both (p : paid C hr x w s) (a : signAt s 0 = base) (b : signAt s 1 = base)
    (c : Bool) : serial C hr x w s c := by
  obtain ⟨r,t,_,u,old⟩ := (lapPaid p a b c true).2.2 (Or.inr rfl)
  have e : signAt (finishLap c true s) 0 = base := (congrArg Prod.fst u).trans a
  have f : signAt (finishLap c true s) 1 = base := (congrArg Prod.snd u).trans b
  obtain ⟨h,bit,j⟩ := lapPaid t e f c false
  refine ⟨r,t,old,h,bit.trans (or_iff_left (by decide)),?_⟩
  intro ok
  obtain ⟨first,last,_,_,v⟩ := j (Or.inl ok)
  exact ⟨first,last,v.trans old⟩

end Seeker.Serial326

namespace Seeker.Result326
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
open Cycle326 Run326 Serial326 Binding326

/-- The reference trace consists solely of single-ring native knocks.
    Four and two are measured against the whole paid continuation profile. -/
theorem reference (p : paid C hr x w s) (a : signAt s 0 = base) (b : signAt s 1 = base) :
    remaining C x (straight 4 w) = remaining C x w ∧
    remaining C x (straight 2 w) ≠ remaining C x w := by
  rw [← transfer p a false 4,← transfer p a false 2]
  have t := timing p a b true false
  exact ⟨t.1,fun h => Bool.noConfusion (t.2.mp h).1⟩

variable {V : Type*}

theorem periods (p : paid C hr x w s) (a : signAt s 0 = base) (b : signAt s 1 = base)
    (r : Index → Signs) (h : represents C x w r) (l : Bool) :
    fourAt (r ∘ slot l) := by
  obtain ⟨f,d⟩ := reference p a b
  exact ⟨(h l 4).mpr f,fun e => d ((h l 2).mp e)⟩

theorem realizes (p : paid C hr x w s) (a : signAt s 0 = base) (b : signAt s 1 = base) :
    represents C x w (label true) := by
  intro l n
  rw [slotCode,← transfer p a l n,profile p a,b]

/-- The conditional elimination on arbitrary stable answers, with an exact
    converse. No assumed product in the representation predicate. -/
theorem criterion (p : paid C hr x w s) (a : signAt s 0 = base) (b : signAt s 1 = base)
    (R : Index → V) (st : stableAnswers R) :
    (∃ r : Index → Signs, (∀ i j, R i = R j ↔ r i = r j) ∧ represents C x w r) ↔
    ∀ i j, R i = R j ↔ productReading (point i) = productReading (point j) := by
  constructor
  · rintro ⟨r,e,h⟩
    exact (fullIff R st).mp ⟨r,e,periods p a b r h⟩
  · intro h
    refine ⟨label true,?_,realizes p a b⟩
    intro i j
    rw [h]
    exact ⟨fun e => congrArg Binding326.bits e,fun e =>
      (sectionCode i).symm.trans ((congrArg decode e).trans (sectionCode j))⟩

/-- Even a many-to-one recoding of all paid answers of the plain receiver
    cannot implement the two returns in one dictionary. -/
theorem noRepair (hc : 1 ≤ C) (p : paid C hr x w s)
    (a : signAt s 0 = base) (b : signAt s 1 = base)
    (r : Index → Signs) (via : ∀ i j,
      recorded C x w s false i = recorded C x w s false j → r i = r j) :
    ¬ represents C x w r := by
  intro h
  have e := actual hc p a b false
  exact plainCannot r (fun i j k => via _ _ (((e i).2.2 j).mpr k)) (periods p a b r h)

theorem application (hc : 1 ≤ C) (p : paid C hr x w s)
    (a : signAt s 0 = base) (b : signAt s 1 = base) : trial C hr x w s := by
  have e := actual hc p a b
  have eq (i j : Index) : recorded C x w s true i = recorded C x w s true j ↔
      productReading (point i) = productReading (point j) :=
    ((e true i).2.2 j).trans ⟨fun h =>
      (sectionCode i).symm.trans ((congrArg decode h).trans (sectionCode j)),fun h => congrArg Binding326.bits h⟩
  exact ⟨fun n => (alone p n).1, fun c l n => (rounds p a c l n).1,
    both p a b,transfer p a,fun c i => ⟨(e c i).1,(e c i).2.1⟩,
    selected hc p a b,realizes p a b,eq,
    Turn321.shifts (fun i j => (eq i j).trans (products i j)),noRepair hc p a b⟩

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
  exact ⟨a,d,g,t,wr,cl,keep,task,initial,extra,s,p,e,l,r,application hc p l r⟩

end Seeker.Result326

namespace Seeker.Control326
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
open Cycle326 Run326 Contact326

theorem correction (p : paid C hr x w s) (l : Bool) :
    paid C hr x (adjust l w) (adjusted l s) ∧
    (adjusted l s).1 = s.1 ∧
    patternOf (adjusted l s) = (signAt s 0,newLabel l (signAt s 1)) := by
  have z := (contactPaid p (!l)).1
  have d : patternOf (contact (!l) s) = (signAt s 0,if l then signAt s 1 else (signAt s 1).swap) := by
    cases l
    · exact Cancel321.reversed s
    · rfl
  have t := turnPaid z 1
  have h := (alone z 2).2.2
  refine ⟨turnPaid t 1,?_,?_⟩
  · cases l <;> rfl
  · exact h.trans (congrArg (fun k : Pattern => (k.1,spin (spin k.2))) d)

theorem corrected (l : Bool) (a : Signs) :
    newLabel l (drive false l a) = spin a := by
  rcases a with ⟨i,j⟩
  cases l <;> cases i <;> cases j <;> decide

theorem distinct :
    newLabel true Cycle326.one ≠ newLabel false Cycle326.one := by decide

/-- The same plain answer can now generate two different next answers. -/
theorem ambiguity :
    drive false true Cycle326.two = drive false false base ∧
    spin Cycle326.two ≠ spin base := by decide

theorem run (p : paid C hr x w s) (a : signAt s 0 = base) (l : Bool) (n : ℕ) :
    paid C hr x (walk l n w) (room l n s) ∧
    (room l n s).1 = s.1 ∧ patternOf (room l n s) = (base,spin^[n] (signAt s 1)) := by
  induction n with
  | zero => exact ⟨p,rfl,Prod.ext a rfl⟩
  | succ n ih =>
    obtain ⟨q,g,e⟩ := ih
    have f : signAt (room l n s) 0 = base := congrArg Prod.fst e
    have b : signAt (room l n s) 1 = spin^[n] (signAt s 1) := congrArg Prod.snd e
    obtain ⟨t,j,d⟩ := once q f false l
    obtain ⟨k,u,v⟩ := correction t l
    have xw : walk l (n+1) w = adjust l (leg false l (walk l n w)) :=
      Function.iterate_succ_apply' (fun y => adjust l (leg false l y)) n w
    have xs : room l (n+1) s = adjusted l (nextRoom false l (room l n s)) :=
      Function.iterate_succ_apply' (fun z => adjusted l (nextRoom false l z)) n s
    rw [xw,xs,Function.iterate_succ_apply']
    have i : signAt (nextRoom false l (room l n s)) 0 = base := congrArg Prod.fst d
    have r : signAt (nextRoom false l (room l n s)) 1 =
        drive false l (signAt (room l n s) 1) := congrArg Prod.snd d
    rw [i,r,b,corrected] at v
    exact ⟨k,u.trans (j.trans g),v⟩

/-- The actual corrected histories match the ordinary knock profile at
    every depth. This uses two distinct decoders and so evades noRepair. -/
theorem imitation (p : paid C hr x w s) (a : signAt s 0 = base) (l : Bool) (n : ℕ) :
    paid C hr x (walk l n w) (room l n s) ∧
    remaining C x (walk l n w) = remaining C x (straight n w) := by
  obtain ⟨q,g,e⟩ := run p a l n
  obtain ⟨t,j,k⟩ := alone p n
  rw [a] at k
  exact ⟨q,(Held320.samePattern q t (g.trans j.symm) (e.trans k.symm)).2.1⟩

end Seeker.Control326
