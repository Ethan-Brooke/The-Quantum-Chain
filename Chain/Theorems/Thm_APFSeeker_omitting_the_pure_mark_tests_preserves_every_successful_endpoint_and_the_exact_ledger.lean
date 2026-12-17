/-
APF Foundation Ledger — private research, Seeker 208
name: APFSeeker_omitting_the_pure_mark_tests_preserves_every_successful_endpoint_and_the_exact_ledger
title: Omitting only positive mark reads keeps the full original endpoint and the precise resource set in every ledger
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Original OneWorld word rules, Seeker 138, 150, 173, 204, 205 and 207.
statement: Omitting only positive mark reads keeps the full original endpoint and the precise resource set in every ledger. The physical application uses the supplied original receiver only. Each alternative is a separately offered word.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_OmittingOnlyTheMarkReadsOfAnOriginalWordAndProgrammingALiteralMemory

set_option autoImplicit false

namespace Seeker.Route208

open APFOne APFPaper1.Continuation APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Interface149 (eight)
open Seeker.Time185 Seeker.Frame194
open APFPaper6.TurnRule3 (Num4)
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Mass206 Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202 Seeker.Fixed204
open Seeker.Joint205
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickSecond madePairF gainPair)
open APFPaper6.TurnRule3 (V3)
open Seeker.Kept198 (word applyWire W runsWire)
open Seeker.Knock132 (after nativeWord)
open LawsOfForm
open Seeker.Mass207
open Seeker.Contact (Memory)

theorem skimStep {g h : Ctx} (f : Fr g h) {x y : St g} {z : St h}
    (e : step g h f x z) (eq : x.1 = y.1) :
    Executes step (skim f) y (act f y) ∧ z.1 = (act f y).1 := by
  obtain ⟨p,rfl⟩ := e
  refine ⟨?_,WordGrid138.fragment f eq⟩
  cases f with
  | grid b u =>
    change APFPaper6.TiedGrid.runs u x.1 at p
    rw [eq] at p
    exact ⟨_,⟨p,rfl⟩,rfl⟩
  | marks a u =>
    cases u with
    | wire => exact ⟨_,⟨trivial,rfl⟩,rfl⟩
    | read => rfl
  | knockBoth => exact ⟨_,⟨trivial,rfl⟩,rfl⟩

theorem keptStep (i : Ctx) {g h : Ctx} (f : Fr g h) :
    keptByFragments keptFrag i (skim f) = keptFrag i g h f := by
  cases f with
  | marks a u =>
    cases u <;> simp [skim,Word.single,keptByFragments,keptFrag,APFMark.Words.keptFrag]
  | grid => simp [skim,Word.single,keptByFragments]
  | knockBoth => simp [skim,Word.single,keptByFragments]

theorem keepAppend (i : Ctx) {g h k : Ctx} (w : Word Fr g h) (t : Word Fr h k) :
    keptByFragments keptFrag i (w.append t) =
      keptByFragments keptFrag i w ∪ keptByFragments keptFrag i t := by
  induction w with
  | nil => simp [Word.append,keptByFragments]
  | cons f u ih => simp only [Word.append,keptByFragments,ih,Finset.union_assoc]

theorem exactLedger (i : Ctx) {g h : Ctx} (w : Word Fr g h) :
    keptByFragments keptFrag i (loose w) = keptByFragments keptFrag i w := by
  induction w with
  | nil => rfl
  | cons f u ih => rw [loose,keepAppend,keptStep,ih,keptByFragments]

theorem sameCharge {g h : Ctx} (w : Word Fr g h) : charge (loose w) = charge w :=
  exactLedger gTwo w

theorem endpoint {g h : Ctx} (w : Word Fr g h) {x : St g} {z : St h}
    (e : Executes step w x z) : Executes step (loose w) x z := by
  induction w with
  | nil => exact e
  | cons f u ih =>
    obtain ⟨m,j,t⟩ := e
    have k := (skimStep f (y := x) j rfl).1
    rw [← j.2] at k
    exact (executes_append step _ _ _ _).mpr ⟨m,k,ih t⟩

theorem replay {g h : Ctx} (w : Word Fr g h) {x y : St g} {z : St h}
    (e : Executes step w x z) (eq : x.1 = y.1) :
    ∃ v : St h, Executes step (loose w) y v ∧ z.1 = v.1 := by
  induction w with
  | nil =>
    subst z
    exact ⟨y,rfl,eq⟩
  | cons f u ih =>
    obtain ⟨m,j,t⟩ := e
    obtain ⟨k,l⟩ := skimStep f j eq
    obtain ⟨v,r,s⟩ := ih t l
    exact ⟨v,(executes_append step _ _ _ _).mpr ⟨_,k,r⟩,s⟩

end Seeker.Route208
