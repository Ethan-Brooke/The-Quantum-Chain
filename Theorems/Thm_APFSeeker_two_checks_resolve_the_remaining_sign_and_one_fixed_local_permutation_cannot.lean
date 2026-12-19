/-
APF Foundation Ledger — private research, Seeker 295
name: APFSeeker_two_checks_resolve_the_remaining_sign_and_one_fixed_local_permutation_cannot
title: Two checks resolve the remaining sign and one fixed local permutation cannot
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 291, 293, 294 and master c9a3405e.
statement: Two checks resolve the remaining sign and one fixed local permutation cannot. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheTimingOfOneRelativeCheckForAPairOfOppositeLifts

set_option autoImplicit false

namespace Seeker.Switch295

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

theorem oneMiss (f : Fin 4 → Fin 4) (h : Function.Injective f) :
    ∃ a : Pair, Track294.bit (leftOnly f a) =
      Track294.bit (leftOnly f (jPhase (jPhase a))) := by
  have lem : ∀ i k : Fin 4, i ≠ k →
      ∃ j : Fin 4, Track294.bit (i,j) = Track294.bit (k,j+2) := by decide +kernel
  obtain ⟨j,e⟩ := lem (f 0) (f 2) (fun eq => (by decide : (0 : Fin 4) ≠ 2) (h eq))
  exact ⟨(0,j),e⟩

theorem split (a : Pair) :
    answers two a ≠ answers two (jPhase (jPhase a)) := by
  rcases a with ⟨i,j⟩
  revert i j
  decide +kernel

theorem twoIff (a d : Pair) (e : view a = view d) :
    answers two d = answers two a ↔ d = a := by
  rcases (Track294.viewIff _ _).mp e with rfl|rfl
  · exact iff_of_true rfl rfl
  · exact ⟨fun r => False.elim (split a r.symm),fun r => congrArg (answers two) r⟩

theorem back (a : Pair) :
    run motion two a = a ∧ ∀ t, run motion (one t) a = a := by
  rcases a with ⟨i,j⟩
  revert i j
  decide +kernel

end Seeker.Switch295
