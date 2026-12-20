/-
APF Foundation Ledger — private research, Seeker 281
name: APFSeeker_a_wire_that_can_leave_a_feedback_cell_blank_must_copy_it_if_its_place_is_missing
title: If a native word omits a place and can leave its feedback blank then it copies that raw form
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 280 and the original joined world, wires, held pair and clock laps on master 26b12017.
statement: If a native word omits a place and can leave its feedback blank then it copies that raw form. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_RunsOfTheTwoRingsOnTheOriginalClockAndTheTestForABlankFeedbackCell

set_option autoImplicit false

namespace Seeker.Own281

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFOccupant.RingWordsSpread (RMove)
open APFOccupant.RingWords (knockAtCtx permCtx)
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord)
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

theorem draw {v : Form} {a b c : Memory} (tr : traceMem v a b c) (e : Expr) :
    tracks v (drawCell twoModulators.dims a e) (drawCell twoModulators.dims b e)
      (drawCell twoModulators.dims c e) := by
  cases e with
  | blank => exact fun _ h => False.elim (Bool.false_ne_true h)
  | var k =>
    simp only [drawCell]
    split
    · exact tr.1 _
    · split
      · exact tr.2 _
      · exact fun _ h => False.elim (Bool.false_ne_true h)
  | cross => simp [tracks,drawCell]
  | beside => simp [tracks,drawCell]

theorem propagate {v : Form} {a b c : Memory} (tr : traceMem v a b c)
    (f : Wire twoModulators.dims) :
    traceMem v (runWire _ f a) (runWire _ f b) (runWire _ f c) :=
  ⟨fun i => draw tr (f.1 i),fun j => draw tr (f.2 j)⟩

theorem one (i : Fin 2) {v : Form} {g h : Ctx} (f : Fr g h)
    (miss : inrE gTwo i ∉ keptFrag gTwo g h f) (x y z : St g)
    (seen : Watch i v g.2 x.2 y.2 z.2) :
    Watch i v h.2 (act f x).2 (act f y).2 (act f z).2 := by
  cases f with
  | grid => exact seen
  | marks a f =>
    cases f with
    | read => exact seen
    | wire w =>
      rename_i b
      obtain ⟨e,tr,bad⟩ := seen
      change b = twoModulators at e
      subst b
      exact ⟨rfl,propagate tr w,(Raw280.preserve i w miss y.2).trans bad⟩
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

/-- The middle memory follows the syntactic action only. Neither guards
    nor paid reachability are assumed for this auxiliary valuation. -/
theorem many (i : Fin 2) {v : Form} {g h : Ctx} (w : Word Fr g h)
    {x y z : St g} {r s : St h} (miss : inrE gTwo i ∉ charge w)
    (seen : Watch i v g.2 x.2 y.2 z.2) (l : Executes step w x r) (d : Executes step w z s) :
    ∃ k : St h, Watch i v h.2 r.2 k.2 s.2 := by
  induction w with
  | nil =>
    subst r
    subst s
    exact ⟨y,seen⟩
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,p⟩ := l
    obtain ⟨_,⟨_,rfl⟩,q⟩ := d
    rw [charge,keptByFragments,Finset.mem_union,not_or] at miss
    exact ih (y := act f y) miss.2 (one i f miss.1 x y z seen) p q

theorem initial (a c : Memory) (j : Port) :
    traceMem (c.2 j) a (pin j) c := by
  refine ⟨fun _ _ h => False.elim (Bool.false_ne_true h),?_⟩
  intro k _ h
  by_cases e : k = j
  · rw [e]
  · simp only [pin] at h
    split at h
    · contradiction
    exact False.elim (Bool.false_ne_true h)

theorem copy {p : LocalWord} {x z r s : Room} (i : Fin 2) (j : Port)
    (dom : ∀ m : Memory, Raw280.side i m = false → value (m.2 j) = true)
    (test : Raw280.side i (pin j) = false)
    (miss : inrE gTwo i ∉ charge p) (l : Executes step p x r) (d : Executes step p z s)
    (blank : r.2.2 j = .blank) : s.2.2 j = z.2.2 j := by
  obtain ⟨k,_,tr,h⟩ := many i p (v := z.2.2 j) (y := (x.1,pin j)) miss
    ⟨rfl,initial x.2 z.2 j,test⟩ l d
  exact tr.2 j blank (dom k.2 h)

end Seeker.Own281
