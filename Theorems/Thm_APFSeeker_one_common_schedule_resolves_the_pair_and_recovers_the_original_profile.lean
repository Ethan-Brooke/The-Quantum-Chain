/-
APF Foundation Ledger — private research, Seeker 295
name: APFSeeker_one_common_schedule_resolves_the_pair_and_recovers_the_original_profile
title: One common schedule resolves the pair and recovers the original profile
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 291, 293, 294 and master c9a3405e.
statement: One common schedule resolves the pair and recovers the original profile. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_complete_check_word_executes_exactly_on_agreeing_answers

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

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem trial (h : served C hr b w s a) :
    (∀ d, ready C b (buildWord script w d) ↔ d = a) ∧
    (∀ ks : List (Option Bool), (run update ks s).1 = s.1 ∧
      context89 (run update ks s).2 1 = context89 s.2 1) ∧
    served C hr b (buildWord script w a) (run update script s) a ∧
    Withdraw191.joined C hr b w (buildWord script w a) s (run update script s) :=
  ⟨answer h,fun ks => preserved ks s,returns h,coincide h (returns h) (preserved script s).1.symm⟩

theorem double (h : served C hr b w s a) (p q : V3) :
    let l := Track294.twiceWord w true
    let r := Track294.twiceWord w false
    let d := Track294.afterTwo a true
    let e := Track294.afterTwo a false
    SameFuture Track294.shift view d e ∧ ¬ SameFuture command view d e ∧
    (ready C b (buildWord script l d) ∧ ¬ready C b (buildWord script r d)) ∧
    (ready C b (buildWord script r e) ∧ ¬ready C b (buildWord script l e)) := by
  obtain ⟨x,y,_,_,_,f,_⟩ := Track294.double h p q
  have ne : Track294.afterTwo a false ≠ Track294.afterTwo a true := by
    rcases a with ⟨i,j⟩
    exact (show ∀ i j : Fin 4, Track294.afterTwo (i,j) false ≠
      Track294.afterTwo (i,j) true by decide) i j
  exact ⟨f,fun z => ne ((resolved _ _).mp z),
    ⟨(answer x _).mpr rfl,fun z => ne ((answer y _).mp z).symm⟩,
    (answer y _).mpr rfl,fun z => ne ((answer x _).mp z)⟩

end Seeker.Switch295
