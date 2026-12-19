/-
APF Foundation Ledger — private research, Seeker 296
name: APFSeeker_the_gate_pairing_is_a_half_turn_and_the_common_choice_preserves_both_readings
title: The gate pairing is a half turn and the common choice preserves both readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 278, 291, 294, 295 and master c9a3405e.
statement: The gate pairing is a half turn and the common choice preserves both readings. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_OneSwitchForChoosingBetweenOppositePairsOnTheServedSector

set_option autoImplicit false

namespace Seeker.Fold296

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
open Seeker.Reference292
open APFPaper6.TurnRule3 (V3)
open Seeker.Home293 (fits)
open APFTwoG.TwoWays (jquarter)
open Seeker.Track294 (view turn checked)
open APFSib.Predictor (run SameFuture)
open Seeker.Contact (Memory)
open APFMark.Inside (drawCell sideAt)
open Seeker.Track294 (afterTwo twiceRoom twiceWord)

theorem table (c : Bool) (i : Fin 4) :
    arrange c (Interface149.input i,eight i) =
      (Interface149.input (if c then i else i+2),eight (if c then i else i+2)) := by
  apply Prod.ext
  · revert c i
    decide +kernel
  · funext k
    revert c i k
    decide +kernel

theorem orbit (a : Pair) : view (select a) = view a := by
  apply Eq.symm
  rw [Track294.viewIff]
  unfold select half
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem reprIff (a d : Pair) : select a = select d ↔ view a = view d := by
  constructor
  · intro e
    exact (orbit a).symm.trans ((congrArg view e).trans (orbit d))
  · intro e
    rcases (Track294.viewIff _ _).mp e with rfl|rfl
    · rfl
    · rcases a with ⟨i,j⟩
      revert i j
      decide +kernel

theorem settled (a : Pair) : select (select a) = select a ∧ eight (select a).1 3 = true := by
  refine ⟨(reprIff _ _).mpr (orbit a),?_⟩
  rcases a with ⟨i,j⟩
  revert i j
  decide +kernel

end Seeker.Fold296
