/-
APF Foundation Ledger — private research, Seeker 280
name: APFSeeker_the_syntax_of_a_wire_carries_each_missing_place_test_through_any_common_native_word
title: Without a place address the equality of two raw outputs would collapse a second pair differing on that place
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 279 and the original joined world, wires, held pair and clock laps on master 26b12017.
statement: Without a place address the equality of two raw outputs would collapse a second pair differing on that place. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_RawFormProbesAndTheZeroRecordReturnOfTheTwoRings

set_option autoImplicit false

namespace Seeker.Raw280

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

theorem draw {m n a b : Memory} (tr : Transfers m n a b) (e : Expr) :
    drawCell twoModulators.dims m e = drawCell twoModulators.dims n e →
    drawCell twoModulators.dims a e = drawCell twoModulators.dims b e := by
  induction e with
  | blank => exact fun _ => rfl
  | var k =>
    simp only [drawCell]
    split
    · exact tr.1 _
    · split
      · exact tr.2 _
      · exact fun _ => rfl
  | cross x ih =>
    simp only [drawCell,Form.cross.injEq]
    exact ih
  | beside x y ih jh =>
    simp only [drawCell,Form.beside.injEq]
    exact fun h => ⟨ih h.1,jh h.2⟩

theorem propagate {m n a b : Memory} (tr : Transfers m n a b)
    (f : Wire twoModulators.dims) :
    Transfers (runWire _ f m) (runWire _ f n) (runWire _ f a) (runWire _ f b) :=
  ⟨fun i => draw tr (f.1 i),fun j => draw tr (f.2 j)⟩

theorem preserve (i : Fin 2) (f : Wire twoModulators.dims)
    (miss : inrE gTwo i ∉ (APFMark.Words.keptFrag twoModulators twoModulators
      twoModulators (.wire twoModulators f)).map (inrE gTwo)) (s : Memory) :
    side i (runWire twoModulators.dims f s) = side i s := by
  classical
  by_contra bad
  apply miss
  apply Finset.mem_map.mpr
  refine ⟨i,?_,rfl⟩
  change i ∈ APFMark.Words.keptFrag twoModulators twoModulators twoModulators
    (.wire twoModulators f)
  rw [APFMark.Words.keptFrag]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,rfl,i.isLt,s,bad⟩

theorem one (i : Fin 2) {g h : Ctx} (f : Fr g h)
    (miss : inrE gTwo i ∉ keptFrag gTwo g h f) (x y : St g)
    (seen : Flag i g.2 x.2 y.2) :
    Flag i h.2 (act f x).2 (act f y).2 := by
  cases f with
  | grid => exact seen
  | marks a f =>
    cases f with
    | read => exact seen
    | wire w =>
      rename_i b
      obtain ⟨e,r,s,tr,bad⟩ := seen
      change b = twoModulators at e
      subst b
      refine ⟨rfl,runWire _ w r,runWire _ w s,propagate tr w,?_⟩
      rw [preserve i w miss r,preserve i w miss s]
      exact bad
  | knockBoth a =>
    exfalso
    apply miss
    change inrE (a,twoModulators) i ∈
      keptFrag (a,twoModulators) _ _ (.knockBoth a)
    rw [APFMark.KeptOfTwo.the_coupled_step_keeps_exactly_the_two_marks_records]
    refine Finset.mem_map.mpr ⟨i,?_,rfl⟩
    fin_cases i
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem many (i : Fin 2) {g h : Ctx} (w : Word Fr g h)
    {x y : St g} {r s : St h} (miss : inrE gTwo i ∉ charge w)
    (seen : Flag i g.2 x.2 y.2) (l : Executes step w x r) (d : Executes step w y s) :
    Flag i h.2 r.2 s.2 := by
  induction w with
  | nil =>
    subst r
    subst s
    exact seen
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,p⟩ := l
    obtain ⟨_,⟨_,rfl⟩,q⟩ := d
    rw [charge,keptByFragments,Finset.mem_union,not_or] at miss
    exact ih miss.2 (one i f miss.1 x y seen) p q

theorem different {i : Fin 2} {b : MCtx} {x y : APFMark.Words.St b}
    (seen : Flag i b x y) : x ≠ y := by
  intro eq
  subst y
  obtain ⟨_,a,c,tr,ne⟩ := seen
  have e : a = c := Prod.ext (funext fun j => tr.1 j rfl) (funext fun j => tr.2 j rfl)
  exact ne (congrArg (side i) e)

end Seeker.Raw280
