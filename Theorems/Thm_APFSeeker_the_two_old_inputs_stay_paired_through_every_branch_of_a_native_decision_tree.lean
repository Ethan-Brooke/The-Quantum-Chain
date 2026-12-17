/-
APF Foundation Ledger — private research, Seeker 247
name: APFSeeker_the_two_old_inputs_stay_paired_through_every_branch_of_a_native_decision_tree
title: No finite native decision tree can distinguish the two original packets with the same memory
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Past245 and Read246.
statement: No finite native decision tree can distinguish the two original packets with the same memory. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoHeldSamplesAndAChoiceMadeByTheMarks

set_option autoImplicit false

namespace Seeker.Timing247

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

open Seeker.Source242
open APFOne.FieldContinuation (terminal Tree)

theorem sameList (d : ℤ) {g : Ctx} (x : St g) :
    SignInputs.listed (partner d x) = SignInputs.listed x := by
  funext f
  obtain ⟨f,(⟨j,rfl⟩|⟨j,rfl⟩)⟩ := f
  · cases j <;> rfl
  · rfl

theorem nextPair (d : ℤ) {g h : Ctx} (w : Word Fr g h) (x : St g) :
    ∃ e, terminal w (partner d x) = partner e (terminal w x) := by
  induction w generalizing d with
  | nil => exact ⟨d,rfl⟩
  | cons f w ih =>
    obtain ⟨_,e,a⟩ := fragment d f x
    simp only [terminal,a]
    exact ih e _

/-- This is the installed finite policy evaluator. It even allows a free
decision on failure and a new budget at each attempt. -/
theorem everyPolicy {A : Type} {g : Ctx} (t : Tree A g) (d : ℤ) (x : St g) :
    FieldContinuation.answer t (partner d x) = FieldContinuation.answer t x := by
  classical
  induction t generalizing d with
  | leaf => rfl
  | look test yes no a b =>
    simp only [FieldContinuation.answer,sameList,a,b]
  | attempt C w yes no a b =>
    have k : InClass C _ (partner d x) ⟨_,w⟩ ↔ InClass C _ x ⟨_,w⟩ :=
      and_congr_left fun _ => everyWord d w x
    obtain ⟨e,z⟩ := nextPair d w x
    simp only [FieldContinuation.answer,k,z,a,b]

theorem oldPolicy {A : Type} (t : Tree A gTwo) (m : Memory) :
    FieldContinuation.answer t (source m (factors false false)) =
    FieldContinuation.answer t (source m (factors true true)) := by
  have h := liftBack 0 (Fork240.cross true true)
  rw [reverseBoth] at h
  have fst := congrArg (fun s : Room => s.1) h
  have e : partner (0-3) (source m (factors true true)) = source m (factors false false) :=
    Prod.ext fst rfl
  rw [← e]
  exact everyPolicy _ _ _

end Seeker.Timing247
