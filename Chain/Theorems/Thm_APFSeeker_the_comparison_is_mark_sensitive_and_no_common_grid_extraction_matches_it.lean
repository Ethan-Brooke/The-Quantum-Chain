/-
APF Foundation Ledger — private research, Seeker 292
name: APFSeeker_the_comparison_is_mark_sensitive_and_no_common_grid_extraction_matches_it
title: The comparison is mark sensitive and no common grid extraction matches it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 221, 278 and 291, master e6e14ea4.
statement: The comparison is mark sensitive and no common grid extraction matches it. The original mark receiver and the supplied one-way model have different operations.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_same_serving_process_supports_the_two_relative_questions_after_every_flight

set_option autoImplicit false

namespace Seeker.Reference292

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

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

/-- Both calibrated orders use this one comparator. The common half turn
    preserves its two flags while reversing the original offer. -/
theorem orders {v : LocalWord} {t : Room} (d : Way278.Distinction C hr b w v s t) :
    ready C b (runBoth w) ∧ ¬ ready C b (runBoth v) ∧
    ready C b (runBoth (jPath (jPath w))) ∧ ¬ allowed C b (jPath (jPath w)) ∧
    (flags s).1 = (flags t).1 ∧
    Complete C hr b (w.append (pulse false)) (flags s) ∧
    Complete C hr b (v.append (pulse false)) (flags t) := by
  have x := d.1
  have y := d.2.1
  have z := jPaid (jPaid x)
  exact ⟨(finalIff x).1.mpr ⟨rfl,rfl⟩,
    fun ok => Bool.false_ne_true (((finalIff y).1.mp ok).1),
    (finalIff z).1.mpr ⟨rfl,rfl⟩,
    fun ok => Bool.false_ne_true ((fixedRead z).1.mp ok),
    d.2.2.1,(stamp x).1,(stamp y).1⟩

/-- The reference stays at 3. Only the signal makes a half turn.
    The wire runs on both inputs and the first output changes.
    Every common successful word still has identical traveling data. -/
theorem fieldBoundary (h : served C hr b w s (0,3)) (m : ℕ) :
    let x := room101 m s
    let y := room101 m (travel s 2)
    let u := w.append (laps101 m)
    let v := (walk w 2).append (laps101 m)
    served C hr b u x (0,3) ∧ served C hr b v y (2,3) ∧
    x.1 = y.1 ∧ context89 x.2 1 = context89 y.2 1 ∧
    Complete C hr b (u.append (pulse false)) (flags x) ∧
    Complete C hr b (v.append (pulse false)) (flags y) ∧
    Cells151.bit (flags x) (site 0) = true ∧ Cells151.bit (flags y) (site 0) = false ∧
    ready C b (runBoth u) ∧ ¬ ready C b (runBoth v) ∧
    (∀ {g : Ctx} (p : Word Fr gTwo g) {r t : St g},
      Executes step p x r → Executes step p y t →
      r.1 = t.1 ∧
      ¬ ∃ D : APFPaper6.TiedGrid.St → Prop,
        (D r.1 ↔ ready C b (runBoth u)) ∧ (D t.1 ↔ ready C b (runBoth v))) := by
  have l := Way278.flyPaid h m
  obtain ⟨r,e,d⟩ := laps h 2 m
  have yes := (finalIff l).1.mpr ⟨rfl,rfl⟩
  have no : ¬ ready C b (runBoth ((walk w 2).append (laps101 m))) :=
    fun ok => Bool.false_ne_true (((finalIff r).1.mp ok).1)
  refine ⟨l,r,e.symm,d.symm,(stamp l).1,(stamp r).1,(outputs l.2.2).1,
    (outputs r.2.2).1,yes,no,?_⟩
  intro g p a b u v
  have q := Way278.common p e.symm u v
  refine ⟨q,?_⟩
  rintro ⟨D,fits,other⟩
  exact no (other.mp (q ▸ fits.mpr yes))

end Seeker.Reference292
