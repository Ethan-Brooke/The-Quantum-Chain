/-
APF Foundation Ledger — private research, Seeker 295
name: APFSeeker_a_first_ring_change_respects_the_joint_sign_exactly_when_it_respects_opposites
title: A first ring change respects the joint sign exactly when it respects opposites
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 291, 293, 294 and master c9a3405e.
statement: A first ring change respects the joint sign exactly when it respects opposites. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_FourChecksOnTheFirstHeldRing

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

theorem criterion (f : Fin 4 → Fin 4) (a : Pair) :
    view (leftOnly f a) = view (leftOnly f (jPhase (jPhase a))) ↔
      f (a.1+2) = f a.1 + 2 := by
  have far : ∀ j : Fin 4, j+2 ≠ j := by decide
  rw [Track294.viewIff]
  simp only [leftOnly,jPhase,Prod.mk.injEq,far,and_false,false_or,and_true]

theorem lossless (a : Pair) : leftOnly perm (leftOnly perm a) = a := by
  rcases a with ⟨i,j⟩
  revert i j
  decide +kernel

theorem breaks (a : Pair) :
    view (leftOnly perm a) ≠ view (leftOnly perm (jPhase (jPhase a))) := by
  rw [ne_eq,criterion]
  exact (show ∀ i : Fin 4, perm (i+2) ≠ perm i + 2 by decide) a.1

theorem resolved (a d : Pair) : SameFuture command view a d ↔ d = a := by
  refine ⟨fun h => ?_,?_⟩
  · rcases (Track294.viewIff _ _).mp (show view a = view d from h []) with e|e
    · exact e
    · subst d
      exact False.elim (breaks a (h [false]))
  · rintro rfl _
    rfl

end Seeker.Switch295
