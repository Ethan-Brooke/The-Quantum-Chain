/-
APF Foundation Ledger — private research, Seeker 251
name: APFSeeker_the_same_visible_sides_and_first_modulator_allow_opposite_second_readings
title: The two knocks return both visible place sides but change the syntax and the held output
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200 and Ancestry250.
statement: The two knocks return both visible place sides but change the syntax and the held output. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_trial_realizes_every_relative_turn_and_only_one_keeps_the_copy

set_option autoImplicit false

namespace Seeker.Side251

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD rev J)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord after)
open APFSib.JointSheets
open Seeker.Sheet222 (joint eqSign)
open Seeker.Test231 (twice testWord checked finish)
open Seeker.Homes223 (toJ toN)
open Seeker.Read246
open APFTwoG.TwoWays (firstOpen jcmul)
open LawsOfForm APFOccupant.AnyRings APFOccupant.RingWords
open APFMark.Inside (Wire twoModulators runWire drawCell readsCell firstOf secondOf signZ)

open Seeker.Timing247
open Seeker.Source242 (partner everyWord fragment)
open APFOne.FieldContinuation (Tree)

open Seeker.Origin248 (bottom entrance)
open Seeker.Raw243 (headings)
open Seeker.Knock132 (heldAfter nativeRuns nativeCost)
open Seeker.Source241 (actualTurn opposed alive)
open Seeker.Five097 (canonical97)

open Seeker.Contact249
open Seeker.Origin248 (earlierSign turns counts)
open APFPaper6.TwoWaysGrid (JField)
open Seeker.Ancestry250
open APFOccupant.RingWordsSpread (RMove)
open APFSib.K2OnTallies (sMove sRun)
open APFOccupant APFSib.FormInSteps
open APFMark.Inside (sideAt)

theorem doubleSyntax (u : Form) : Form.cross (Form.cross u) ≠ u := by
  induction u with
  | blank => exact fun e => nomatch e
  | cross x ih => exact fun e => ih (Form.cross.inj e)
  | beside x y _ _ => exact fun e => nomatch e

theorem afterTwo (s : Room) :
    (delayed s).2.1 = s.2.1 ∧
    (delayed s).2.2 9 = Form.cross (Form.cross (s.2.2 9)) ∧
    (delayed s).2.2 9 ≠ s.2.2 9 ∧
    value ((delayed s).2.2 9) = value (s.2.2 9) ∧
    (∀ k, sideAt twoModulators.dims twoModulators.content k (delayed s).2 =
      sideAt twoModulators.dims twoModulators.content k s.2) := by
  have eq : value ((delayed s).2.2 9) = value (s.2.2 9) := Bool.not_not _
  have own : (delayed s).2.1 = s.2.1 := by
    funext j
    fin_cases j <;> rfl
  refine ⟨own,rfl,doubleSyntax (s.2.2 9),eq,?_⟩
  intro k
  fin_cases k
  · rfl
  · change (value (s.2.1 1) || !value ((delayed s).2.2 9)) =
        (value (s.2.1 1) || !value (s.2.2 9))
    rw [eq]

theorem firstAndSides (s : Room) (h : stable s)
    (F : _ → _ → (Fin 2 → Bool) → D)
    (m : F s.1 (firstOf s.2)
      (fun j => sideAt twoModulators.dims twoModulators.content j s.2) = reading s 1) :
    F (delayed s).1 (firstOf (delayed s).2)
      (fun j => sideAt twoModulators.dims twoModulators.content j (delayed s).2) ≠
      reading (delayed s) 1 := by
  have u : (fun j : Fin 2 => sideAt twoModulators.dims twoModulators.content j (delayed s).2) =
      (fun j : Fin 2 => sideAt twoModulators.dims twoModulators.content j s.2) :=
    funext (afterTwo s).2.2.2.2
  intro bad
  apply noInternal s h (fun g r => F g r
    (fun j => sideAt twoModulators.dims twoModulators.content j s.2)) m
  exact (congrArg (F (delayed s).1 (firstOf (delayed s).2)) u).symm.trans bad

end Seeker.Side251
