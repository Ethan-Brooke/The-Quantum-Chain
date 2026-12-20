/-
APF Foundation Ledger — private research, Seeker 287
name: APFSeeker_the_partner_uses_ordinary_updates_while_the_source_finishes_the_original_motion
title: The physical sign write and fixed seven ordinary updates leave the source endpoint intact
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 285 and 286 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: The physical sign write and fixed seven ordinary updates leave the source endpoint intact. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_single_live_wire_drives_the_partner_from_the_source_and_never_moves_either_place_side

set_option autoImplicit false

namespace Seeker.Raw287

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight input)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFOccupant.RingWordsSpread (RMove)
open APFOccupant.RingWords (knockAtCtx permCtx)
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord)
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open APFSib.MobiusOccupant.OwnSteps (ownStep ownStepCtx)
open Seeker.Split150 (tick)
open Seeker.Setting282 (common)
open Seeker.Orient283
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)
open Seeker.Response284 Seeker.Raw286

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room}
variable {r : Stage} {p q : Fin 4}

theorem sent (h : atCut C hr b w s r (held q)) :
    atCut C hr b (w.append send) (written s) r (busy r,(held q).2) := by
  have e : Executes step send s (written s) := ⟨_,⟨trivial,rfl⟩,rfl⟩
  have c : charge send ⊆ keys := by rw [cost]; exact Finset.empty_subset _
  have lit : ∀ i, value ((written s).2.1 i) = true := by
    intro i
    fin_cases i <;> exact h.2.1 _
  have task := Series150.keepsTask C hr s (written s) rfl lit h.1.2.2.1
  refine ⟨addRun C hr b _ _ _ _ h.1 e c task,lit,?_,?_⟩
  · have x : context89 (written s).2 0 = context89 s.2 0 := by
      refine Prod.ext rfl ?_
      funext i
      fin_cases i <;> rfl
    exact x.trans h.2.2.1
  · rw [registerSign s (h.2.1 1),h.2.2.1,h.2.2.2]


theorem active (h : atCut C hr b w s r (held q)) :
    atCut C hr b (w.append observe) (result s) (play waitThree r)
      (finishOther (busy r,(held q).2)) := by
  rw [observe,← Word.append_assoc,← Word.append_assoc]
  exact turnsOther (waiting (sent h))

open APFMark.Inside (firstOf)

theorem literal (s : Room) :
    firstOf (result s).2 = firstOf (rest s).2 ∧ (result s).1 = s.1 := by
  refine ⟨Prod.ext ?_ ?_, rfl⟩
  · funext i
    fin_cases i
    rfl
  · funext i
    fin_cases i <;> rfl



theorem atFirst (s : Room) :
    firstOf (result (begun s)).2 = firstOf (after 0 s).2 := by
  rw [(literal (begun s)).1,exactReturn]

end Seeker.Raw287
