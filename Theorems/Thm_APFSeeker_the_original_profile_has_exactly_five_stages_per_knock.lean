/-
APF Foundation Ledger — private research, Seeker 186
name: APFSeeker_the_original_profile_has_exactly_five_stages_per_knock
title: Exactly five distinguishable stages from the input change through rest
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The original class, one native zero-key tick and the full paid profile comparison.
statement: Two cuts in one knock have the same class exactly when their update indices truncated at four agree. The same holds with the full spent union.
-/
import Theorems.Thm_APFSeeker_the_full_paid_B01_profile_first_stops_changing_at_update_four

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


open Seeker.Cells151 (residual)

/-- A native tick is total and has empty charge. Prefixing that tick to an arbitrary
    original continuation transfers equality of the classes to the next classes. -/
theorem forward (C : NNReal) (k : Fin 2) (x y : Room) (e : cls C x = cls C y) :
    cls C (act (tick k) x) = cls C (act (tick k) y) := by
  let w : LocalWord := .single (tick k)
  have bare : charge w = ∅ := by
    change keptFrag _ _ _ (tick k) ∪ ∅ = ∅
    rw [Split150.keptTick,Finset.union_empty]
  have pull (z : Room) (u : WordFrom Fr gTwo) :
      InClass C gTwo z ⟨u.1,w.append u.2⟩ ↔ InClass C gTwo (act (tick k) z) u := by
    have go : Executes step w z (act (tick k) z) := ⟨_,⟨trivial,rfl⟩,rfl⟩
    rw [Close124.fitsAfter C w go,bare,Finset.empty_union]
    rfl
  apply Quot.sound
  funext u
  apply propext
  rw [← pull,← pull,← reads,← reads C y,e]

/-- Once a deterministic trace reaches rest, no two earlier states could have
    agreed. Otherwise moving their common future up to rest gives an earlier rest. -/
theorem stages {α : Type*} (x : ℕ → α)
    (shift : ∀ i j, x i = x j → x (i+1) = x (j+1))
    (stop : ∀ t, x t = x (t+1) ↔ 4 ≤ t) (i j : ℕ) :
    x i = x j ↔ min i 4 = min j 4 := by
  have tail (t : ℕ) (ht : 4 ≤ t) : x 4 = x t := by
    induction t,ht using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ih.trans ((stop n).mpr hn)
  have repeatEq (a b : ℕ) (e : x a = x b) (n : ℕ) : x (a+n) = x (b+n) := by
    induction n with
    | zero => exact e
    | succ n ih => exact shift _ _ ih
  have early (a b : ℕ) (lt : min a 4 < min b 4) (e : x a = x b) : False := by
    have h := repeatEq a b e (3-a)
    rw [show a + (3-a) = 3 by omega, ← tail (b+(3-a)) (by omega)] at h
    exact (by decide : ¬ 4 ≤ 3) ((stop 3).mp h)
  constructor
  · intro e
    exact le_antisymm (le_of_not_gt (fun lt => early _ _ lt e.symm))
      (le_of_not_gt (fun lt => early _ _ lt e))
  · intro h
    by_cases eq : i = j
    · rw [eq]
    exact (tail i (by omega)).symm.trans (tail j (by omega))

theorem five (C : NNReal) (k : Fin 2) (s : Room) (p : Phase) (hp : atPhase k s p)
    (fit : calibration gTwo keys ≤ cap C gTwo) (i j : ℕ) :
    (cls C (cut k s i) = cls C (cut k s j) ↔ min i 4 = min j 4) ∧
    (residual C (cut k s i) = residual C (cut k s j) ↔ min i 4 = min j 4) := by
  have whole := stages (fun t => cls C (cut k s t))
    (fun a b e => forward C k _ _ e) (fun t => (clock C k s p hp fit t).1) i j
  refine ⟨whole,⟨fun e => whole.mp ?_,fun e => toSpent C _ _ (whole.mpr e)⟩⟩
  have grid := (Trace150.cutGrid k s i).trans (Trace150.cutGrid k s j).symm
  apply Quot.sound
  exact ReturnTest.agree_gives_same_profile C _ _ ⟨grid,Cells151.allValues C _ _ fit e⟩

end Seeker.Profile186
