/-
APF Foundation Ledger — private research, Seeker 292
name: APFSeeker_the_original_contact_computes_both_relative_openings_from_the_four_signs
title: The original contact computes both relative openings from the four signs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 221, 278 and 291, master e6e14ea4.
statement: The original contact computes both relative openings from the four signs. The original mark receiver and the supplied one-way model have different operations.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_way_observes_the_two_relative_supports_on_alternative_words

set_option autoImplicit false

namespace Seeker.Reference292

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (readCell)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Domain089 (context89)
open APFMark.Inside (twoModulators Wire runWire)
open Seeker.Destination291
open APFTwoG (NumG)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open Seeker.Orbit101 (laps101 room101)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem onPins (h : paired s a) :
    value (s.2.2 4) = eight a.1 3 ∧ value (s.2.2 8) = eight a.1 7 ∧
    value (s.2.2 13) = eight a.2 3 ∧ value (s.2.2 17) = eight a.2 7 := by
  have p := congrArg Prod.snd h.1
  have q := congrArg Prod.snd h.2
  exact ⟨congrFun p 3,congrFun p 7,congrFun q 3,congrFun q 7⟩

theorem outputs (h : paired s a) :
    Cells151.bit (flags s) (site 0) = firstB a ∧
    Cells151.bit (flags s) (site 1) = secondB a := by
  obtain ⟨p,q,r,t⟩ := onPins h
  let X := fun x y : Bool => (!(!x || !(!y))) || (!(!(!x) || !y))
  change (X (value (s.2.2 4)) (value (s.2.2 17)) ||
    !(X (value (s.2.2 8)) (value (s.2.2 13)))) = firstB a ∧
    (X (value (s.2.2 4)) (value (s.2.2 13)) ||
    X (value (s.2.2 8)) (value (s.2.2 17))) = secondB a
  rw [p,q,r,t]
  clear h p q r t
  rcases a with ⟨i,j⟩
  revert i j
  decide +kernel

theorem originalComparison (h : paired s a) (rec : Rc → Bool) (k : Fin 3) :
    (Cells151.bit (flags s) (site 0) = true ↔ accepts rec k true (asOne s)) ∧
    (Cells151.bit (flags s) (site 1) = true ↔
      APFTwoG.MarkWorld.InClass k (rec,asOne s) (secondQ k)) := by
  rw [(outputs h).1,(outputs h).2]
  exact ⟨(twoQuestions h rec k).1.symm,(twoQuestions h rec k).2.symm⟩

theorem preservesSigns (s : Room) (r : Bool) :
    (put r s).1 = s.1 ∧ (put r s).2.1 = s.2.1 ∧
    reading (put r s) = reading s ∧ context89 (put r s).2 1 = context89 s.2 1 ∧
    (∀ i : Fin 18, i.val ≠ 1 → i.val ≠ 2 → (put r s).2.2 i = s.2.2 i) := by
  refine ⟨rfl,?_,rfl,?_,?_⟩
  · funext i
    fin_cases i <;> rfl
  · refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> intro u v <;> first | rfl | exact False.elim (u rfl) | exact False.elim (v rfl)

end Seeker.Reference292
