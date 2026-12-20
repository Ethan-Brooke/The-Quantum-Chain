/-
APF Foundation Ledger — private research, Seeker 317
name: APFSeeker_the_sum_and_difference_of_a_sign_pair_and_its_double_turn_have_opposite_nonzero_minors
title: Raw sum and difference have determinant four and minus four and cannot fit any single pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 231 and 231A, 232, 233, 261, 307, Sib 626 and master 36ec144.
statement: Raw sum and difference have determinant four and minus four and cannot fit any single pair. The original world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_banks_display_the_original_raw_array_and_its_double_knock_on_every_held_input

set_option autoImplicit false

namespace Seeker.Meet317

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

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open APFMark.Inside (signZ drawCell knockFirstWire knockSecondWire)
open Seeker.Test231

theorem single (z w : GaussianInt) : minor (pairM z w) = 0 := by
  simp [minor,pairM]
  ring

theorem minors (s : Room) :
    let A := joint s.2
    minor (A + twice A) = 4 ∧ minor (A - twice A) = -4 := by
  rw [raw]
  generalize signAt s 0 = p
  generalize signAt s 1 = q
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem noPair (s : Room) (z w : GaussianInt) :
    let A := joint s.2
    A + twice A ≠ pairM z w ∧ A - twice A ≠ pairM z w := by
  obtain ⟨l,r⟩ := minors s
  constructor
  · intro e
    exact (by decide : (4:ℤ) ≠ 0) (l.symm.trans ((congrArg minor e).trans (single z w)))
  · intro e
    exact (by decide : (-4:ℤ) ≠ 0) (r.symm.trans ((congrArg minor e).trans (single z w)))

theorem noRepack (s y z : Room) :
    let A := joint s.2
    ¬ Executes step (testWord (A + twice A)) y z ∧
    ¬ Executes step (testWord (A - twice A)) y z := by
  intro A
  rw [offerIff,offerIff,raw y]
  have bothBad := noPair s (valNum (signAt y 0)) (valNum (signAt y 1))
  exact ⟨fun h => bothBad.1 h.1,fun h => bothBad.2 h.1⟩

end Seeker.Meet317
