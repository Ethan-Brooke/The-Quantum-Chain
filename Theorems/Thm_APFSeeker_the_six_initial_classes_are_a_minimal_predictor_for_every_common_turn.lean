/-
APF Foundation Ledger — private research, Seeker 310
name: APFSeeker_the_six_initial_classes_are_a_minimal_predictor_for_every_common_turn
title: The six initial classes are a minimal predictor for every sequence of common turns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, B01, B06, master 0d4007d, 308 and 309, Sib 019ccbb, Builder 536.
statement: The six initial classes are a minimal predictor for every sequence of common turns. Profiles from the specified original histories include spent keys. Test bits denote admission of separate words. No mandatory preparation or basis reduction is asserted.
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

theorem sixRun (l : List Bool) (p : Headings) :
    run sixStep l (compress p) = compress (run bothTurn l p) := by
  induction l generalizing p with
  | nil => rfl
  | cons t l ih =>
    simp only [run]
    have h : sixStep t (compress p) = compress (bothTurn t p) := by
      unfold sixStep
      rw [represent,← moves]
      rfl
    rw [h,ih]

theorem sixPredicts : Predicts bothTurn showInput sixStep sixRead compress := by
  intro l p
  rw [sixRun,sixRead,represent]
  rfl

theorem precise (p q : Headings) :
    SameFuture bothTurn showInput p q ↔ compress p = compress q := by
  constructor
  · intro h
    have h₀ : bits (viewAt p) = bits (viewAt q) := h []
    exact congrArg number ((reconstruct _ (prepared p)).symm.trans
      ((congrArg decode h₀).trans (reconstruct _ (prepared q))))
  · intro h l
    rw [← sixPredicts l p,← sixPredicts l q,h]

theorem sixStates : Nat.card (CausalState bothTurn showInput) = 6 := by
  let e : CausalState bothTurn showInput ≃ Fin 6 :=
    { toFun := Quotient.lift compress (fun p q h => (precise p q).mp h)
      invFun := fun i => Quotient.mk _ (seed i)
      left_inv := by
        intro x
        refine Quotient.inductionOn x (fun p => Quotient.sound ?_)
        apply (precise (seed (compress p)) p).mpr
        exact (congrArg number (each _).1).trans (each _).2
      right_inv := fun i => (congrArg number (each i).1).trans (each i).2 }
  rw [Nat.card_congr e]
  simp

theorem sixMinimum {X : Type} [Finite X] (act : Bool → X → X) (read : X → Code)
    (f : Headings → X) (h : Predicts bothTurn showInput act read f) :
    6 ≤ Nat.card X := by
  rw [← sixStates]
  exact no_predictor_has_fewer_states_than_there_are_causal_states _ _ act read f h

end Seeker.Probes310
