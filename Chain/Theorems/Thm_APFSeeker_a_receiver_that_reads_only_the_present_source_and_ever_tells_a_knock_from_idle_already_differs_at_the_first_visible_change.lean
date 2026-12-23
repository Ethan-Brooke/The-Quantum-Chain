/-
name: APFSeeker_a_receiver_that_reads_only_the_present_source_and_ever_tells_a_knock_from_idle_already_differs_at_the_first_visible_change
title: A receiver that reads only the present source and ever tells a knock from idle already differs at the first visible change
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 332 of the packet 350 to 353 (251 sources), Closet seeker/332/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 1. A receiver that stays as it is on idle and applies one rule to its own state and the source's present signs is already changed at the first
    sample after the source shows its first change, if any later reading of it tells the knock from idle. Its state may hold any memory.
 2. On the original trial the receiver's own cell reads this at the second update, before the receiver's signs have moved. The same run then finishes the
    task at three keys.
 Sources, in order: Latch332, Relay332, First332.
note: Said of the original two-ring occupant and its alignment (actualJointTwo, alignTwo), or of the finite inputs named. Rows 4020 and 4021 have what that occupant does not meet; so these stand as calculations on it. That the counted joint must do such a test is not claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S332_TheLatchedSampleOfTheSourceAndItsRelay
import Theorems.Thm_APFSeeker_two_fixed_links_that_sample_the_source_start_the_other_ring_at_the_second_or_at_the_fourth_update_with_the_same_settled_futures_part_1
import Definitions.Def_APFSeeker_S330_TheVisibleSignsOfARingOnTheWayToItsNextRest_part_1
import Definitions.Def_APFSeeker_S319_TheWiresThatWriteTheProductOrTheConjugateBeforeTheCopyAndTheRenewedService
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
namespace Seeker.Impulse330
end Seeker.Impulse330
namespace Seeker.Latch332
end Seeker.Latch332
namespace Seeker.Motion330
end Seeker.Motion330
namespace Seeker.Native331
end Seeker.Native331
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

namespace Seeker.Latch332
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
open Motion330 Impulse330 Pulse330 Sense331
open Interface149 (Phase eightHeld)

theorem twice (b a : Bool) : flip b (flip b a) = a := by cases b <;> cases a <;> rfl

theorem restore (b : Bool) (z : Bank) : put b (put b z) = z := by
  funext j
  fin_cases j <;> first | exact twice b (z 0) | rfl

theorem clean (z : Bank) : put false z = z := by
  funext j
  fin_cases j <;> first | rfl | exact (show flip false (z 0) = z 0 by unfold flip; cases z 0 <;> rfl)

theorem parity (a b c : Bool) : (flip c a != flip c b) = (a != b) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem reverseLocal (r : Raw) : localTurn (localTurn r) = r := by
  have e : armed (localTurn r) = armed r := by
    change ((flip (armed r) r.1 != flip (armed r) (r.2 0)) == r.2 4) = _
    rw [parity]
    rfl
  unfold localTurn at e
  rw [localTurn,localTurn,e,twice,restore]

theorem reverseWrite (u : Signs) (r : Raw) : write u (write u r) = r := by
  change (r.1,put (r.1 != want u) (put (r.1 != want u) r.2)) = _
  rw [restore]

theorem quiet (r : Raw) (h : armed r = false) : localTurn r = r := by
  rw [localTurn,h,clean]
  apply Prod.ext
  · change flip false r.1 = r.1
    unfold flip
    cases r.1 <;> rfl
  · rfl

theorem atBase (q : Phase) : localTurn (ring q) = ring q := by
  apply quiet
  fin_cases q <;> rfl

theorem release (q : Phase) : localTurn (save (ring q)) = trigger (ring q) := by
  have a : armed (save (ring q)) = true := by fin_cases q <;> rfl
  rw [localTurn,a]
  change (flip true (ring q).1, put true (put true (ring q).2)) = _
  rw [restore]
  fin_cases q <;> rfl

theorem single (r : Raw) :
    (save r).1 = r.1 ∧ seen (save r) = seen r ∧ (save r).2 0 = !(r.2 0) ∧
    (∀ i, i ≠ 0 → (save r).2 i = r.2 i) ∧ save r ≠ r := by
  have e : (save r).2 0 = !(r.2 0) := by
    change (true != r.2 0) = _
    cases r.2 0 <;> rfl
  refine ⟨rfl,rfl,e,?_,?_⟩
  · intro i hi
    fin_cases i <;> first | rfl | exact (hi rfl).elim
  · intro h
    rw [h] at e
    cases a : r.2 0 <;> rw [a] at e <;> contradiction

end Seeker.Latch332

namespace Seeker.Relay332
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
open Native331 Latch332 Port331 Motion330
open APFMark.Inside (a_listed_cell_drawn_is_that_cell)
open Return304 (oneWire push instruction runOne)
open Fiber220 (toggle)

theorem executes (k : Bool) (s : Room) : runWith (send k) s (pushAt k s) := by
  refine ⟨runOne _ _,?_,rfl,funext (a_listed_cell_drawn_is_that_cell twoModulators.dims s.2)⟩
  change keptFrag gTwo gTwo gTwo (oneWire (link k)) ∪ ∅ ⊆ _
  rw [Finset.union_empty]
  exact Dispatch.wireCost _

theorem source (k : Bool) (s : Room) :
    (rings (pushAt k s)).2 = (rings s).2 := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> rfl

theorem testLocal (s : Room) : readE s (testE false) = armed (rings s).1 := by
  simp only [testE,Bool.false_eq_true,if_false,inv,flipBit]
  have e (a b : Bool) : (!(a != b)) = (a == b) := by cases a <;> cases b <;> rfl
  rw [e]
  rfl

theorem testSource (s : Room) :
    readE s (testE true) = ((rings s).1.1 != want (seen (rings s).2)) := by
  simp only [testE,if_true,inv,flipBit]
  rfl

theorem releaseAt (s : Room) : (rings (pushAt false s)).1 = localTurn (rings s).1 := by
  apply Prod.ext
  · change readE s (toggle (testE false) (.var 2)) = _
    rw [flipBit,testLocal]
    rfl
  · funext i
    fin_cases i
    · change readE s (toggle (testE false) (.var 3)) = _
      rw [flipBit,testLocal]
      rfl
    all_goals rfl

theorem capture (s : Room) :
    (rings (pushAt true s)).1 = Latch332.write (seen (rings s).2) (rings s).1 := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i
    · change readE s (toggle (testE true) (.var 3)) = _
      rw [flipBit,testSource]
      rfl
    all_goals rfl

end Seeker.Relay332

namespace Seeker.First332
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

/-- A repeated, deterministic receiver which sees just one present sample.
    Its state can include arbitrary private memory. -/
theorem necessary {A Un : Type*} (f : Un → A → A) (u : Un) (r : A)
    (h : ∃ n : ℕ, (f u)^[n] r ≠ r) : f u r ≠ r := by
  intro e
  obtain ⟨n,hn⟩ := h
  exact hn (Function.iterate_fixed e n)

theorem detects {A Un B : Type*} (f : Un → A → A) (u : Un) (read : A → B) (r : A)
    (h : ∃ n : ℕ, read ((f u)^[n] r) ≠ read r) (e : read (f u r) = read r) :
    ∃ a b, a ≠ b ∧ read a = read b ∧ f u a = b := by
  refine ⟨r,f u r,Ne.symm (necessary f u r ?_),e.symm,rfl⟩
  obtain ⟨n,hn⟩ := h
  exact ⟨n,fun t => hn (congrArg read t)⟩

theorem stays (p : Phase) (m : ℕ) :
    seen (rawAt p (timeAt false p + m)) = spin (seen (ring p)) := by
  let n := timeAt false p + m
  by_cases e : 4 ≤ n
  · obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le e
    change seen (rawAt p n) = _
    rw [h,Cycle331.settledAlways,After331.shift]
  · have b := Outcome331.bound p false
    have f : 1 ≤ n := by dsimp [n]; omega
    obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le f
    have l : k < 4 := by omega
    have j := firstSign p ⟨k,l⟩
    change seen (rawAt p (k+1)) = (if k+1 < timeAt false p then _ else _) at j
    have a : n = k + 1 := by omega
    have v : ¬ k + 1 < timeAt false p := by dsimp [n] at a; omega
    change seen (rawAt p n) = _
    rw [a,j,if_neg v]

theorem resident {A B : Type*} (p : Phase) (f : Signs → A → A)
    (read : A → B) (a : ℕ → A)
    (stepAt : ∀ m, a (m+1) = f (seen (rawAt p (timeAt false p + m))) (a m))
    (later : ∃ m, read (a m) ≠ read (a 0)) :
    a 1 ≠ a 0 ∧ (read (a 1) = read (a 0) → ¬Function.Injective read) := by
  have iter (m : ℕ) : a m = (f (spin (seen (ring p))))^[m] (a 0) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [stepAt m,stays,ih,Function.iterate_succ_apply']
  obtain ⟨k,h⟩ := later
  have z : a 1 ≠ a 0 := by
    rw [iter 1]
    exact necessary f _ _ ⟨k, fun e => h (congrArg read ((iter k).trans e))⟩
  exact ⟨z,fun e j => z (j e)⟩

end Seeker.First332
