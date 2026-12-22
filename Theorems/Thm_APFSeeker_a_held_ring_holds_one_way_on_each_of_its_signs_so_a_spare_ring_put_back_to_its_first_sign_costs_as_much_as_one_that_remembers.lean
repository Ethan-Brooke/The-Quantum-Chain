/-
name: APFSeeker_a_held_ring_holds_one_way_on_each_of_its_signs_so_a_spare_ring_put_back_to_its_first_sign_costs_as_much_as_one_that_remembers
title: A held ring holds one way on each of its signs, so a spare ring put back to its first sign costs as much as one that remembers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 337 of the packet 350 to 353 (251 sources), Closet seeker/337/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 1. Counted on the original family, a held ring holds just one way on each of its four signs, its first sign included.
 2. So the three receivers of Seeker 336 hold the same number of ways in every delivered context, and the count of ways does not choose between them.
 3. The two ways so held, one on each ring, are the least among families of this type that give the designated number.
 Sources, in order: Count337, Least337, Price337.
note: Said of the original two-ring occupant and its alignment (actualJointTwo, alignTwo), or of the finite inputs named. Rows 4020 and 4021 have what that occupant does not meet; so these stand as calculations on it. That the counted joint must do such a test is not claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S337_TheWaysHeldByEachRingOfTheThreeReceivers
import Theorems.Thm_APFSeeker_the_whole_bill_does_not_choose_between_three_receivers_that_give_the_same_signed_answer_and_keep_four_eight_or_sixteen_paid_futures
import Definitions.Def_APFSeeker_S335_TheSixReturnChecksTheSixteenOrderedPairsAndTheWordThatMeetsThem
import Definitions.Def_APFSeeker_S321_TheFourReferencesTheCancellationPanelAndTheAnswersOfOneHeldPair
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
namespace Seeker.Contact326
end Seeker.Contact326
namespace Seeker.Count337
end Seeker.Count337
namespace Seeker.Extra336
end Seeker.Extra336
namespace Seeker.Least337
end Seeker.Least337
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
namespace Seeker.Whole335
end Seeker.Whole335

namespace Seeker.Count337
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
open Whole335 Actual335 Contact326 Answer336 Extra336

/-- One way on each heading. The reset sign is itself a way. -/
theorem perRing (s : Room) (i : Fin 2) :
    ∑ ab : Bool × Bool, tallyN (family89 s.2) (i,ab) = 1 := by
  let r := context89 s.2 i
  simp only [family89,tallyN,List.map_singleton,List.sum_singleton]
  rw [Finset.sum_eq_single (r.2 3,r.2 7)]
  · exact if_pos ⟨rfl,rfl⟩
  · intro ab _ h
    exact if_neg (fun he => h (Prod.ext he.1.symm he.2.symm))
  · simp

theorem count (s : Room) : ∑ u, tallyN (family89 s.2) u = 2 := by
  rw [Fintype.sum_prod_type]
  simp [perRing]

/-- All designated grid and mark-place readings agree at these paid cuts. -/
theorem listed (p : paid C hr x w s) (q : paid C hr x v t) (g : s.1 = t.1)
    (D : APFOne.Dist gTwo) : D.val s = D.val t := by
  rcases D with ⟨D,(⟨d,rfl⟩|⟨i,rfl⟩)⟩
  · simp only [gridSide,g]
  · change marksSide gTwo i s = marksSide gTwo i t
    simp only [marksSide,sideAt,p.2.2.1.2.1 i,q.2.2.1.2.1 i,Bool.true_or]

end Seeker.Count337

namespace Seeker.Least337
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
open Count337

/-- The count identity on the exact FamilyN type used by family89.
    This is the two-heading specialization corresponding to row 405. -/
theorem total (g : FamilyN 2) :
    ∑ w, tallyN g w = 2 * (g.length : ℤ) := by
  induction g with
  | nil => simp [tallyN]
  | cons a g ih =>
    have h (i : Fin 2) : ∑ ab : Bool × Bool, waysN a (i,ab) = 1 := by
      rw [Finset.sum_eq_single ((a i).2 3,(a i).2 7)]
      · exact if_pos ⟨rfl,rfl⟩
      · intro ab _ e
        exact if_neg (fun he => e (Prod.ext he.1.symm he.2.symm))
      · simp
    have e : ∑ w, waysN a w = 2 := by
      rw [Fintype.sum_prod_type]
      simp [h]
    have t : tallyN (a :: g) = waysN a + tallyN g := by simp [tallyN]
    rw [t]
    simp only [Pi.add_apply,Finset.sum_add_distrib,e,ih,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

/-- The real part alone already excludes an empty receiver family. -/
theorem nonzero (s : Room) (i : Fin 2) : numN (tallyN (family89 s.2)) i ≠ 0 := by
  let r := context89 s.2 i
  have e : numN (tallyN (family89 s.2)) i =
      (⟨APFMark.Inside.signZ (r.2 3), APFMark.Inside.signZ (r.2 7)⟩ : GaussianInt) := by
    unfold numN
    simp only [family89,tallyN,List.map_singleton,List.sum_singleton]
    rw [Finset.sum_eq_single (r.2 3,r.2 7)]
    · have t : waysN (context89 s.2) (i,(r.2 3,r.2 7)) = 1 := if_pos ⟨rfl,rfl⟩
      rw [t,Int.cast_one,one_mul]
    · intro ab _ h
      have t : waysN (context89 s.2) (i,ab) = 0 :=
        if_neg (fun he => h (Prod.ext he.1.symm he.2.symm))
      rw [t,Int.cast_zero,zero_mul]
    · simp
  rw [e]
  generalize r.2 3 = a
  generalize r.2 7 = b
  cases a <;> cases b <;> decide

/-- Compare with every family of this type delivering just the designated
    number. No requirement that the other sign be reset or preserved. -/
theorem least (s : Room) (g : FamilyN 2)
    (same : numN (tallyN g) 1 = numN (tallyN (family89 s.2)) 1) :
    ∑ w, tallyN (family89 s.2) w ≤ ∑ w, tallyN g w := by
  rw [count,total]
  cases g with
  | nil =>
    have z : numN (tallyN ([] : FamilyN 2)) 1 = 0 := by simp [numN,tallyN]
    exact False.elim (nonzero s 1 (same.symm.trans z))
  | cons a g => simp only [List.length_cons,Nat.cast_add,Nat.cast_one]; omega

end Seeker.Least337

namespace Seeker.Price337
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
open Count337 Least337 Whole335 Actual335 Contact326 Answer336 Extra336

theorem minimum (s : Room) (ε : NNReal) :
    usage ε (family89 s.2) = 2 * ε ∧
    ∀ g : FamilyN 2, numN (tallyN g) 1 = numN (tallyN (family89 s.2)) 1 →
      usage ε (family89 s.2) ≤ usage ε g := by
  refine ⟨?_,fun g h => ?_⟩
  · unfold usage
    rw [count,show (2 : ℤ).toNat = (2 : ℕ) from rfl,Nat.cast_ofNat,mul_comm]
  · apply mul_le_mul_of_nonneg_left _ (show 0 ≤ ε from zero_le)
    exact_mod_cast (Int.toNat_le_toNat (least s g h))

/-- The number held by the second ring agrees before any decoder. -/
theorem sameSecond (s : Room) (u v : Pattern → Signs) (a : Pattern) :
    numN (tallyN (family89 (rooms s u a).2)) 1 =
      numN (tallyN (family89 (rooms s v a).2)) 1 := by
  have e : context89 (rooms s u a).2 1 = context89 (rooms s v a).2 1 :=
    (Wire336.layout (output u) (initial s a)).2.trans
      (Wire336.layout (output v) (initial s a)).2.symm
  simp only [numN,family89,tallyN,List.map_singleton,List.sum_singleton,waysN,e]

theorem applyTo (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (z : Result336.comparison C hr x w s) : comparison C hr x w s := by
  refine ⟨z,?_,?_⟩
  · intro a u v
    obtain ⟨m,e,_⟩ := Answer336.ends p f b u a
    obtain ⟨n,j,_⟩ := Answer336.ends p f b v a
    have d := sameSecond s u v a
    refine ⟨m,m.2.2.1.2.2,perRing _,listed m n (e.trans j.symm),d,fun ε => ?_⟩
    obtain ⟨q,h⟩ := minimum (rooms s u a) ε
    exact ⟨m.2.2.2.2.1 ε,q,fun g l => h g (l.trans d.symm)⟩
  · intro k
    obtain ⟨a,h,j,fail,ok,run⟩ := Branch336.split p f b k true
    exact ⟨a,h,j,fail,ok.mpr rfl,run rfl⟩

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
  obtain ⟨a,d,g,t,wr,cl,keep,task,initial,extra,s,p,e,l,r,k⟩ := Result336.named C hc b
  exact ⟨a,d,g,t,wr,cl,keep,task,initial,extra,s,p,e,l,r,applyTo p l r k⟩

end Seeker.Price337
