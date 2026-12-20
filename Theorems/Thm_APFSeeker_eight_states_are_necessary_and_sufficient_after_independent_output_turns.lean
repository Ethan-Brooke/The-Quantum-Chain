/-
APF Foundation Ledger — private research, Seeker 310
name: APFSeeker_eight_states_are_necessary_and_sufficient_after_independent_output_turns
title: Eight states are necessary and sufficient after independent output turns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, B01, B06, master 0d4007d, 308 and 309, Sib 019ccbb, Builder 536.
statement: Eight states are necessary and sufficient after independent output turns. Profiles from the specified original histories include spent keys. Test bits denote admission of separate words. No mandatory preparation or basis reduction is asserted.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_three_fixed_cells_decode_every_aligned_pair_and_commute_with_both_independent_turns

set_option autoImplicit false

namespace Seeker.Probes310
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFOne.ReturnTest APFOne.TurnWriter
open APFMark.Inside (Wire twoModulators runWire sideAt)
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)
open Seeker.Five097 (packed97 bits97 raw97 read97)
open Seeker.Groups097 (family97 group97 sum97)
open Seeker.Kin097 (testedAt97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
open Seeker.Service097 (LocalWord)
open Seeker.Held094 (setWord94 setMemory94)
open Seeker.Families090 (cellTest90)
open Seeker.RingTest (state)
open Seeker.Five097
open Seeker.Groups097 (entry97 members97 phaseClass97 exactClass97 total97 companions97)
open Seeker.Original097 (joint97)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Note156 (numbers)
open Seeker.Persistence308
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Held094 (bits94 memory94)

open Seeker.Persistence309
open APFSib.Predictor
open APFSib.OriginalResidual

theorem bitsRun : Predicts spin bits codeStep id bits := by
  intro l p
  induction l generalizing p with
  | nil => rfl
  | cons k l ih =>
    simp only [run, ← turns]
    exact ih _

theorem alignedRun (l : List D) (p : Headings) (h : aligned p) : aligned (run spin l p) := by
  induction l generalizing p with
  | nil => exact h
  | cons k l ih => exact ih _ (stable _ _ h)

theorem everyCode (u : Code) :
    ∃ (p : Headings) (k : D), spin k (viewAt p) = decode u := by
  revert u
  decide +kernel

theorem eightMinimum {X : Type} [Finite X] (act : D → X → X) (read : X → Code)
    (f : Headings → X) (h : ∀ (l : List D) (p : Headings),
      read (run act l (f p)) = bits (run spin l (viewAt p))) : 8 ≤ Nat.card X := by
  have onto : Function.Surjective read := by
    intro u
    obtain ⟨p,k,hk⟩ := everyCode u
    refine ⟨_, (h [k] p).trans ?_⟩
    change bits (spin k _) = _
    rw [hk,(decoded u).1]
  have bound := Nat.card_le_card_of_surjective read onto
  simpa [Code,Nat.card_eq_fintype_card] using bound

theorem missingTwo : (∀ p : Headings, viewAt p ≠ (a,c) ∧ viewAt p ≠ (c,a)) ∧
    spin (true,false) (viewAt (a,a)) = (c,a) ∧
    spin (false,true) (viewAt (a,a)) = (a,c) := by
  decide +kernel

end Seeker.Probes310
