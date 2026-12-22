/-
name: APFSeeker_the_whole_bill_does_not_choose_between_three_receivers_that_give_the_same_signed_answer_and_keep_four_eight_or_sixteen_paid_futures
title: The whole bill does not choose between three receivers that give the same signed answer and keep four, eight or sixteen paid futures
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 336 of the packet 350 to 353 (251 sources), Closet seeker/336/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 1. Any continuation of the paid service keeps its three keys, so its bill is at least three. Three receivers meet it, on the same keys.
 2. All three show the same signed answer on the second ring. By their paid futures one keeps the four product classes, one the eight raw joints, and
    one all sixteen ordered pairs.
 3. A turn of the first member and a turn of the second give one answer in all three, and in the second a positive read still tells which turned.
 4. Resetting the spare ring gives back the first receiver's whole paid future.
 Sources, in order: Wire336, Answer336, Extra336, Floor336, Branch336, Resume336, Result336.
note: Said of the original two-ring occupant and its alignment (actualJointTwo, alignTwo), or of the finite inputs named. Rows 4020 and 4021 have what that occupant does not meet; so these stand as calculations on it. That the counted joint must do such a test is not claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S336_ThreeReceiversWithOneAnswerAndDifferentSpareSigns
import Theorems.Thm_APFSeeker_six_return_checks_leave_one_additive_reading_of_two_held_rings_and_it_is_the_product_on_one_original_word_that_meets_all_sixteen_pairs
import Theorems.Thm_APFSeeker_a_receiver_that_keeps_all_eight_raw_joints_passes_the_full_service_and_every_renewal_and_the_old_copy_keeps_at_most_four_of_them
import Theorems.Thm_APFSeeker_which_of_four_fixed_references_cancels_the_held_pair_fixes_the_shared_turn_for_a_receiver_that_answers_by_one_held_pair
import Definitions.Def_APFSeeker_S328_ThePlainPanelTheKeptBitAndTheGateThatClosesOnIt
import Theorems.Thm_APFSeeker_one_returned_answer_that_drives_the_same_ring_round_through_either_place_needs_the_shared_turn_and_the_plain_contact_fails_the_second_place
import Definitions.Def_APFSeeker_S319_TheWiresThatWriteTheProductOrTheConjugateBeforeTheCopyAndTheRenewedService
import Theorems.Thm_APFSeeker_a_detectable_simultaneous_turn_and_any_loss_force_both_the_product_and_the_shared_turn
import Theorems.Thm_APFSeeker_a_loss_and_two_surviving_distinctions_force_the_product_even_for_arbitrary_answers
import Theorems.Thm_APFSeeker_each_step_of_the_mark_meeting_preserves_the_carried_task_and_the_complete_three_key_bill
import Theorems.Thm_APFSeeker_one_full_B06_service_yields_the_certain_control_and_an_exact_boundary_on_the_later_reading
import Theorems.Thm_APFSeeker_the_eight_paid_histories_obey_the_knock_condition_for_every_choice_of_the_last_wire

set_option autoImplicit false

namespace Seeker.Actual335
end Seeker.Actual335
namespace Seeker.Answer336
end Seeker.Answer336
namespace Astra.Apparatus316
end Astra.Apparatus316
namespace Astra.RecordRefinement316
end Astra.RecordRefinement316
namespace Seeker.Branch336
end Seeker.Branch336
namespace Seeker.Contact326
end Seeker.Contact326
namespace Seeker.Extra336
end Seeker.Extra336
namespace Seeker.Inside335
end Seeker.Inside335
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
namespace Seeker.Serial335
end Seeker.Serial335
namespace Seeker.Whole335
end Seeker.Whole335

namespace Seeker.Wire336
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

theorem shown (F : Pattern → Pattern) (s : Room) (j : Fin (gTwo.2.dims.2 + 1)) :
    value ((out F s).2.2 j) = showPair (F (patternOf s)) j :=
  eval4 s (fun a => showPair (F a) j)

theorem layout (F : Pattern → Pattern) (s : Room) :
    context89 (out F s).2 0 = stencil (F (patternOf s)).1 ∧
    context89 (out F s).2 1 = stencil (F (patternOf s)).2 := by
  let z := out F s
  let u := F (patternOf s)
  have a (i : Fin 9) :
      value ((firstOf z.2).2 i) = Fin.cases (stencil u.1).1 (stencil u.1).2 i := by
    change value ((out F s).2.2 ⟨i.val,_⟩) = _
    rw [shown]
    fin_cases i <;> rfl
  have b (i : Fin 9) :
      value ((secondOf z.2).2 i) = Fin.cases (stencil u.2).1 (stencil u.2).2 i := by
    change value ((out F s).2.2 ⟨i.val+9,_⟩) = _
    rw [shown]
    fin_cases i <;> rfl
  refine ⟨Prod.ext (a 0) (funext fun j => ?_), Prod.ext (b 0) (funext fun j => ?_)⟩
  · exact a j.succ
  · exact b j.succ

theorem run (p : paid C hr x w s) (F : Pattern → Pattern) :
    paid C hr x (w.append (wireAt (draw F))) (out F s) ∧
    (out F s).1 = s.1 ∧ patternOf (out F s) = F (patternOf s) := by
  have k := applyWire (Meet317.weaken p) (draw F) (fun _ => rfl)
  have liveR (u : Signs) : held (stencil u) := by
    rcases u with ⟨a,b⟩
    rw [APFOccupant.HeldRing.held_iff]
    cases a <;> cases b <;> simp [stencil]
  refine ⟨⟨k.1,k.2.1,⟨k.2.2.1,fun _ => rfl,?_⟩,k.2.2.2⟩,rfl,?_⟩
  · intro j
    fin_cases j
    · exact (layout F s).1.symm ▸ liveR _
    · exact (layout F s).2.symm ▸ liveR _
  · conv => lhs; unfold patternOf signAt
    rw [(layout F s).1,(layout F s).2]
    generalize F (patternOf s) = u
    rcases u with ⟨⟨a,b⟩,c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

end Seeker.Wire336

namespace Seeker.Answer336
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
open Whole335 Actual335 Contact326

theorem ends (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (u : Pattern → Signs) (a : Pattern) :
    paid C hr x (words w u a) (rooms s u a) ∧
    (rooms s u a).1 = s.1 ∧ patternOf (rooms s u a) = output u a := by
  obtain ⟨e,h,r⟩ := Actual335.load p f b a
  obtain ⟨d,g,j⟩ := Wire336.run e (output u)
  rw [r] at j
  exact ⟨d,g.trans h,j⟩

theorem direct (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (u : Pattern → Signs) :
    delivers C hr x (words w u) (Word.nil _) (rooms s u) ∧
    Signed335.reads (rooms s u) Numbers328.numeric := by
  have n : (fun a => signAt (rooms s u a) 1) = quiet ∘ reverseRight := by
    funext a
    exact congrArg Prod.snd (ends p f b u a).2.2
  refine ⟨⟨fun a => ?_,?_⟩,fun a => ?_⟩
  · rw [Word.append_nil]
    exact (ends p f b u a).1
  · rw [n]
    exact Six335.live
  · exact (decodeZero a).symm.trans (congrArg decode (congrFun n a).symm)

theorem compares (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (u : Pattern → Signs) (a d : Pattern) :
    response C x (words w u) a = response C x (words w u) d ↔
      u a = u d ∧ productReading (array a) = productReading (array d) := by
  obtain ⟨m,h,r⟩ := ends p f b u a
  obtain ⟨j,g,t⟩ := ends p f b u d
  have k : output u a = output u d ↔ u a = u d ∧ productReading (array a) = productReading (array d) :=
    by
      change (u a, (quiet ∘ reverseRight) a) = (u d, (quiet ∘ reverseRight) d) ↔ _
      rw [Prod.mk.injEq,Six335.exactly _ Six335.live]
  refine ⟨fun e => k.mp (r.symm.trans ((Held320.recoverPattern m j e).trans t)),fun e => ?_⟩
  exact (Held320.samePattern m j (h.trans g.symm) (r.trans ((k.mpr e).trans t.symm))).2.1

end Seeker.Answer336

namespace Seeker.Extra336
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
open Whole335 Actual335 Contact326 Answer336

theorem raw (a d : Pattern) :
    (extra a = extra d ∧ productReading (array a) = productReading (array d)) ↔
      array a = array d := by
  have k : array a = array d ↔ three a = three d := by
    constructor
    · intro e
      rw [storedBits,storedBits,e]
    · intro e
      exact (roundTrip a).symm.trans ((congrArg (fun t => array (arrange t)) e).trans (roundTrip d))
  rw [k]
  rcases a with ⟨⟨i,j⟩,l,m⟩
  rcases d with ⟨⟨n,o⟩,p,q⟩
  cases i <;> cases j <;> cases l <;> cases m <;>
    cases n <;> cases o <;> cases p <;> cases q <;> decide

theorem sixteen (a d : Pattern) :
    (a.1 = d.1 ∧ productReading (array a) = productReading (array d)) ↔ a = d := by
  constructor
  · rcases a with ⟨x,y⟩
    rcases d with ⟨u,v⟩
    rintro ⟨e,h⟩
    change x = u at e
    subst u
    rcases x with ⟨i,j⟩
    rcases y with ⟨l,m⟩
    rcases v with ⟨p,q⟩
    revert h
    cases i <;> cases j <;> cases l <;> cases m <;> cases p <;> cases q <;> decide
  · rintro rfl
    exact ⟨rfl,rfl⟩

theorem range (k : Signs) (i : Bool) :
    ∃ a : Pattern, output extra a = ((i,false),k) := by
  refine ⟨((i,false),if i then (k.2,!k.1) else k),?_⟩
  rcases k with ⟨j,l⟩
  cases i <;> cases j <;> cases l <;> decide

end Seeker.Extra336

namespace Seeker.Floor336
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
open Whole335

/-- The full charge cannot go down once the original three keys are in.
    The competing suffix may have a different final context. -/
theorem floor (p : paid C hr x w s) {h : Ctx} (v : Word Fr gTwo h) (ε : NNReal) :
    keys ⊆ charge (w.append v) ∧
    3 * ε ≤ ε * calibration gTwo (charge (w.append v)) := by
  have k : charge w = keys := p.2.2.2.1
  have e : bill86 ε w = 3 * ε := p.2.2.2.2.1 ε
  rw [charge_append]
  refine ⟨by rw [k]; exact Finset.subset_union_left,?_⟩
  rw [← e,bill86]
  apply mul_le_mul_of_nonneg_left _ (by exact zero_le)
  change ((charge w).card : NNReal) ≤ ((charge w ∪ charge v).card : NNReal)
  exact_mod_cast (Finset.card_le_card (Finset.subset_union_left :
    charge w ⊆ charge w ∪ charge v))

theorem tie (p : paid C hr x w s) (q : paid C hr x v t) :
    charge w = charge v ∧
    (∀ ε : NNReal, bill86 ε w = 3 * ε ∧ bill86 ε v = 3 * ε) ∧
    (∀ {Y : Type*} (rate : Res gTwo → Y), rate (charge w) = rate (charge v)) := by
  have e : charge w = charge v := p.2.2.2.1.trans q.2.2.2.1.symm
  exact ⟨e,fun ε => ⟨p.2.2.2.2.1 ε,q.2.2.2.2.1 ε⟩,fun r => congrArg r e⟩

end Seeker.Floor336

namespace Seeker.Branch336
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
open Whole335 Answer336 Extra336 Contact326

theorem bit (p : paid C hr x w s) :
    (remaining C x w ⟨gTwo,probe⟩ ↔ (patternOf s).1.1 = true) ∧
    ((patternOf s).1.1 = true → paid C hr x (w.append probe) s) := by
  refine ⟨Close318.test (Meet317.weaken p) 4,fun h => ?_⟩
  have a : Executes step probe s s := (Cells151.readIff _ _ _).mpr ⟨h,rfl⟩
  have j := attach (Meet317.weaken p) probe s.2 a p.2.2.1.2.1 (Cells151.cost _)
  exact ⟨j.1,j.2.1,p.2.2.1,j.2.2.2⟩

theorem split (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (k : Signs) (i : Bool) :
    ∃ a : Pattern,
      patternOf (rooms s clear a) = (base,k) ∧
      patternOf (rooms s extra a) = ((i,false),k) ∧
      ¬ remaining C x (words w clear a) ⟨gTwo,probe⟩ ∧
      (remaining C x (words w extra a) ⟨gTwo,probe⟩ ↔ i = true) ∧
      (i = true → paid C hr x ((words w extra a).append probe) (rooms s extra a)) := by
  obtain ⟨a,h⟩ := Extra336.range k i
  obtain ⟨d,_,j⟩ := ends p f b clear a
  obtain ⟨e,_,t⟩ := ends p f b extra a
  have l : patternOf (rooms s clear a) = (base,k) :=
    by
      have x := congrArg Prod.snd h
      exact j.trans (Prod.ext rfl x)
  have r := t.trans h
  have u := bit d
  have z := bit e
  rw [l] at u
  rw [r] at z
  exact ⟨a,l,r,fun q => Bool.false_ne_true (u.1.mp q),z⟩

theorem classes (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (a d : Pattern) :
    (response C x (words w clear) a = response C x (words w clear) d ↔
      productReading (array a) = productReading (array d)) ∧
    (response C x (words w extra) a = response C x (words w extra) d ↔
      array a = array d) ∧
    (response C x (words w Prod.fst) a = response C x (words w Prod.fst) d ↔ a = d) := by
  rw [compares p f b clear,compares p f b extra,compares p f b Prod.fst]
  exact ⟨and_iff_right rfl,Extra336.raw a d,Extra336.sixteen a d⟩

end Seeker.Branch336

namespace Seeker.Resume336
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
open Answer336 Contact326 Whole335

/-- At any paid presentation, choose an alternative fixed receiver.
    It immediately gives the same second answer. Resetting the spare
    restores the entire paid profile of the original decoder. -/
theorem replaceAt (p : paid C hr x w s) (u : Pattern → Signs) :
    let y := capture u s
    let v := w.append (op u)
    let old := w.append Cut335.decodeWord
    paid C hr x old (closeAt (mirror s)) ∧
    paid C hr x v y ∧ y.1 = (closeAt (mirror s)).1 ∧
    patternOf y = (u (patternOf s),signAt (closeAt (mirror s)) 1) ∧
    charge v = charge old ∧
    (∀ {h : Ctx} (d : Word Fr gTwo h), charge (v.append d) = charge (old.append d)) ∧
    paid C hr x (v.append clean) (Wire336.out reset y) ∧
    remaining C x (v.append clean) = remaining C x old := by
  intro y v old
  obtain ⟨d,g,k⟩ := contactPaid p true
  obtain ⟨h,j,r⟩ := closePaid d
  have orig : paid C hr x old (closeAt (mirror s)) := by
    rw [show old = closing (prepare true w) from Cut335.factor _]
    exact h
  have a : patternOf (closeAt (mirror s)) = (base,panelCode true (patternOf s)) :=
    r.trans (congrArg (fun z => (base,z)) k)
  obtain ⟨e,m,t⟩ := Wire336.run p (output u)
  have back := Wire336.run e reset
  have ch : charge v = charge old := (Floor336.tie.{0} e orig).1
  have eq : y.1 = (closeAt (mirror s)).1 := m.trans (j.trans g).symm
  refine ⟨orig,e,eq,t.trans (Prod.ext rfl (congrArg Prod.snd a).symm),ch,?_,back.1,?_⟩
  · intro l b
    rw [charge_append v b,charge_append old b,ch]
  · exact (Held320.samePattern back.1 orig (back.2.1.trans eq)
      (back.2.2.trans ((congrArg reset t).trans a.symm))).2.1

open Serial335 Inside335

theorem atVisit (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (a : Pattern) : alternative C hr x (logWord schedule w) a := by
  obtain ⟨v,t,y,i,k,_,e,_⟩ := Link335.atEveryPair p f b a
  refine ⟨v,t,i,k,e,fun u => ?_⟩
  obtain ⟨_,z,_,_,n,_,r,h⟩ := replaceAt k u
  exact ⟨z,(Wire336.run k (output u)).2.2.trans (congrArg (output u) e),n,r,h⟩

end Seeker.Resume336

namespace Seeker.Result336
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
open Whole335 Answer336 Extra336 Branch336 Serial335

theorem application (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (r : Joint335.result C hr x w s) : comparison C hr x w s := by
  refine ⟨r,fun v ε => Floor336.floor p v ε,Resume336.atVisit p f b,Answer336.direct p f b,
    ?_,Branch336.classes p f b,Branch336.split p f b⟩
  intro u a
  have d := (ends p f b u a).1
  exact ⟨d,d.2.2.2.1,d.2.2.2.2.1⟩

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
      comparison C hr x w s := by
  intro hr x
  obtain ⟨a,d,g,t,wr,cl,keep,task,initial,extra,s,p,e,l,r,k⟩ := Joint335.named C hc b
  exact ⟨a,d,g,t,wr,cl,keep,task,initial,extra,s,p,e,l,r,application p l r k⟩

end Seeker.Result336
