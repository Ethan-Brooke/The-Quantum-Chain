/-
APF Foundation Ledger — private research, Seeker 186
name: APFSeeker_the_unchanged_paid_questions_select_E4_without_naming_any_candidate_gate
title: Recovery from the eight running marks alone selects E4 up to renaming
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Binary census of 184, rates of 185 and the original B01 class comparison.
statement: One rising trajectory suffices in this class. Either the complete original object or just the continuation family after the entire spent prefix determines the same criterion.
-/
import Theorems.Thm_APFSeeker_a_faithful_description_must_distinguish_the_five_original_stages

set_option autoImplicit false

namespace Seeker.Profile186
open APFSib.EightMarks (Net inputAt run Halves ReadByTwo QuarterTurns HalfTurn relabelNet e4Net)
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

open Seeker.Time185
open APFOne.TurnWriter
open Seeker.Return (cls)
open APFOccupant.OnTheOriginal (Obj profileReading)


open APFSib.EightMarks (run_succ')
open Seeker.Cells151 (residual)

/-- Even just two cuts and one fixed continuation answer exclude a premature
    fixed point. There is no stipulated identification of candidate output gates. -/
theorem oneQuestion (net : Net 8) (bin : Force184.binary net) (h : Fin 4 → Fin 8 → Bool)
    (p q : Fin 8) (a : Halves net h) (b : ReadByTwo h p q)
    (r : QuarterTurns h p q) (sym : HalfTurn net h)
    {Y : Type*} (d : (Fin 8 → Bool) → Y) (u v : Y)
    (thirdRead : d (run net true (h 0) 3) = u)
    (fourthRead : d (run net true (h 0) 4) = v) (sep : u ≠ v) :
    (∃ τ : Equiv.Perm (Fin 8), relabelNet τ net = e4Net) ∧
      ∀ c t, run net (inputAt (c+1)) (h c) t = h (c+1) ↔ 4 ≤ t := by
  rcases rates net bin h p q a b r sym with ok | ⟨_,early⟩
  · exact ok
  · have e3 : run net true (h 0) 3 = h 1 := (early 0 3).mpr (by decide)
    have e4 : run net true (h 0) 4 = h 1 := (early 0 4).mpr (by decide)
    exact False.elim (sep (thirdRead.symm.trans
      ((congrArg d (e3.trans e4.symm)).trans fourthRead)))

/-- All update counts, including zero. The decoder uses the running state alone.
    It can recover the original object for every cut iff the wiring and times agree. -/
theorem decoderIff (C : NNReal) (k : Fin 2) (s : Room)
    (hp : atPhase k s 0) (fit : calibration gTwo keys ≤ cap C gTwo)
    (net : Net 8) (bin : Force184.binary net) (h : Fin 4 → Fin 8 → Bool)
    (p q : Fin 8) (a : Halves net h) (b : ReadByTwo h p q)
    (r : QuarterTurns h p q) (sym : HalfTurn net h) :
    (∃ d : (Fin 8 → Bool) → Obj step resource calibration (cap C) gTwo,
      ∀ t, d (run net true (h 0) t) = cls C (cut k s t)) ↔
    (∃ τ : Equiv.Perm (Fin 8), relabelNet τ net = e4Net) ∧
      ∀ c t, run net (inputAt (c+1)) (h c) t = h (c+1) ↔ 4 ≤ t := by
  constructor
  · rintro ⟨d,back⟩
    apply oneQuestion net bin h p q a b r sym d _ _ (back 3) (back 4)
    exact fun eq => (by decide : min 3 4 ≠ min 4 (4 : ℕ)) ((five C k s 0 hp fit 3 4).1.mp eq)
  · rintro ⟨_,arrival⟩
    let x := run net true (h 0)
    apply (faithful C k s 0 hp fit x).1.mpr
    have shift (i j : ℕ) (e : x i = x j) : x (i+1) = x (j+1) := by
      unfold x at *
      rw [run_succ',run_succ',e]
    have stop (t : ℕ) : x t = x (t+1) ↔ 4 ≤ t := by
      unfold x
      rw [run_succ',eq_comm]
      exact (rests net h a 0 t).trans (arrival 0 t)
    exact fun i j => (stages x shift stop i j).mp

/-- Requiring only residual word answers, with the original prefix already paid,
    yields exactly the same selection as requiring the B01 object. -/
theorem chargedIff (C : NNReal) (k : Fin 2) (s : Room)
    (hp : atPhase k s 0) (fit : calibration gTwo keys ≤ cap C gTwo)
    (net : Net 8) (bin : Force184.binary net) (h : Fin 4 → Fin 8 → Bool)
    (p q : Fin 8) (a : Halves net h) (b : ReadByTwo h p q)
    (r : QuarterTurns h p q) (sym : HalfTurn net h) :
    (∃ d : (Fin 8 → Bool) → WordFrom Fr gTwo → Prop,
      ∀ t, d (run net true (h 0) t) = residual C (cut k s t)) ↔
    (∃ τ : Equiv.Perm (Fin 8), relabelNet τ net = e4Net) ∧
      ∀ c t, run net (inputAt (c+1)) (h c) t = h (c+1) ↔ 4 ≤ t := by
  have pair := faithful C k s 0 hp fit (run net true (h 0))
  exact (pair.2.trans pair.1.symm).trans (decoderIff C k s hp fit net bin h p q a b r sym)

end Seeker.Profile186
