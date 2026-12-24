/-
name: APFSib_A_hold_of_the_data_brings_the_reference_back_turned_by_one_number_of_knocks_and_asking_that_the_number_be_nought_loses_nothing_and_is_needed
title: A hold of the data brings the reference back turned by one number of knocks and asking that the number be nought loses nothing and is needed
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 On two data rings the lines of the two movers, one after the other, are a run, and the first alone is not. Every ring line crossed once, the reference among them, does nothing to the data and leaves another form.
 Proved here: ph_tells, a_hold_of_the_data_exactly_when_the_reference_comes_back_turned, every_hold_of_the_data_has_its_run, its_run_leaves_one_form, runs_of_own_lines, the_condition_is_needed, the_first_line_alone_is_no_run, the_exchange_is_a_run.
note: Research, carried under record 196. It stands under no end by itself. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_EveryLineCrossedOnceAndTheExchangeMadeByTheTwoMovers
import Theorems.Thm_APFSib_Lines_crossed_that_leave_the_reference_ring_reading_as_it_did_are_a_run_and_every_hold_of_the_data_is_had_by_one_and_equal_runs_leave_one_form_in_every_mark
import Theorems.Thm_APFSib_What_a_run_of_crossings_does_to_a_familys_number_is_one_matrix_that_the_crossings_settle_and_each_run_has_a_way_back_whose_matrix_is_the_adjoint
import Definitions.Def_APFSib_ARunOnTheDataAsLinesCrossedThatBringTheReferenceBackToItsReading
import Definitions.Def_APFSib_TheMatrixOfARunOnTheDataAndRunsOneAfterAnotherAndTheRunsThatTest

set_option autoImplicit false

namespace APFSib.DrawnOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFSib.TheMoverDrawn

variable {n : ℕ}

theorem ph_tells : ∀ a b c d : Bool, ph a b = ph c d → a = c ∧ b = d := fun a b c d h => by
  revert h; cases a <;> cases b <;> cases c <;> cases d <;> simp [ph, Complex.ext_iff] <;> norm_num

/-- **1. The old condition, by the reference alone.** Lines crossed are a hold of the data exactly when the reference ring is brought back, turned by one number of knocks from every form -/
theorem a_hold_of_the_data_exactly_when_the_reference_comes_back_turned (u : List (Name (n + 1) 2)) :
    APFSib.EveryContext.IsHold (onTheData n) (crossed u) ↔ ∃ k : ℕ, ∀ x : Settled' n, refOf (crossed u x) = on^[k] (refOf x) := by
  obtain ⟨σ, e, h⟩ := a_run_on_outputs (twoMovers n) u
  have at0 : ∀ x : Settled' n, refOf (crossed u x) = on^[e 0] (outOf x.1 (σ 0)) := fun x => by rw [refOf, outOf_crossed, h]
  constructor
  · intro H
    refine ⟨e 0, fun x => ?_⟩
    have s0 : σ 0 = 0 := by
      by_contra c
      -- some data ring comes to read what the reference read
      obtain ⟨r, hr⟩ : ∃ r : Fin n, σ r.succ = 0 := by
        have ne : σ⁻¹ 0 ≠ 0 := fun c' => c (by have := congrArg σ c'; simpa using this.symm)
        exact ⟨(σ⁻¹ 0).pred ne, by rw [Fin.succ_pred]; simp⟩
      -- knock the data and not the reference: that ring's reading goes back, where a hold would have it go on
      let p : Fin (n + 1) → Out := fun _ => (false, false)
      let q : Fin (n + 1) → Out := fun r => if r = 0 then (false, false) else (true, false)
      have kn : data (restAt q) = cknock (data (restAt p)) := by
        apply phases_tell; funext s
        have k : ∀ o : Outs n, phases (cknock o) s = Complex.I * phases o s := fun o => by
          show ph (xor (o (s, !false)) (!false)) (xor (o (s, !true)) (!true)) = _
          have t : ∀ a b : Bool, ph (xor b (!false)) (xor a (!true)) = Complex.I * ph a b := by intro a b; cases a <;> cases b <;> simp [ph]
          exact t _ _
        rw [k, phases_data, phases_data, outOf_restAt, outOf_restAt]
        simp [p, q, ph, Fin.succ_ne_zero]
      have g := congrFun (congrArg phases (H.knock (restAt p) (restAt q) kn)) r
      have k : ∀ o : Outs n, phases (cknock o) r = Complex.I * phases o r := fun o => by
        show ph (xor (o (r, !false)) (!false)) (xor (o (r, !true)) (!true)) = _
        have t : ∀ a b : Bool, ph (xor b (!false)) (xor a (!true)) = Complex.I * ph a b := by intro a b; cases a <;> cases b <;> simp [ph]
        exact t _ _
      change phases (data (crossed u (restAt q))) r = phases (cknock (data (crossed u (restAt p)))) r at g
      rw [k, phases_data, phases_data, outOf_crossed, outOf_crossed, outOf_restAt, outOf_restAt, h, h] at g
      simp only [ph_on, hr, p, q, if_neg c, if_true] at g
      have i0 : ∀ m : ℕ, (Complex.I : ℂ) ^ m ≠ 0 := fun m => pow_ne_zero m Complex.I_ne_zero
      have s1 : star (Complex.I ^ e 0) ≠ 0 := star_ne_zero.2 (i0 _)
      have f1 : ph true false = Complex.I := rfl
      have f2 : ph false false = 1 := rfl
      rw [f1, f2] at g
      simp only [star_mul', mul_one] at g
      have c1 : star (Complex.I : ℂ) = -Complex.I := by simp
      rw [c1] at g
      have g' : (star (Complex.I ^ e 0) * Complex.I ^ e r.succ) * (2 * Complex.I) = 0 := by linear_combination -g
      exact (mul_ne_zero (mul_ne_zero s1 (i0 _)) (mul_ne_zero two_ne_zero Complex.I_ne_zero)) g'
    rw [at0, s0]; rfl
  · rintro ⟨k, hk⟩
    obtain ⟨w, hw⟩ := does_if_the_reference_stays h (by
      by_contra c
      have k0 : ∀ p : Fin (n + 1) → Out, on^[e 0] (p (σ 0)) = on^[k] (p 0) := fun p => by
        have := hk (restAt p); rw [at0, refOf, outOf_restAt] at this; exact this
      have k1 := k0 fun _ => (false, false)
      have k2 := k0 (Function.update (fun _ => (false, false)) 0 (true, true))
      rw [Function.update_of_ne c, Function.update_self, k1] at k2
      have := congrArg (fun p : Out => ph p.1 p.2) k2
      simp only [ph_on] at this
      have := mul_left_cancel₀ (pow_ne_zero k Complex.I_ne_zero) this
      simp [ph] at this; norm_num at this)
    exact is_a_hold hw

/-- **2. Nothing is lost.** Whatever a hold of the data does to the data, a run does, and leaves the reference as it was -/
theorem every_hold_of_the_data_has_its_run {u : List (Name (n + 1) 2)} (h : APFSib.EveryContext.IsHold (onTheData n) (crossed u)) : ∃ v : DataRun n, ∀ x : Settled' n, data (crossed v.lines x) = data (crossed u x) := by
  obtain ⟨H, hH⟩ := APFSib.EveryContext.every_hold_rearranges_the_outputs (onTheData n) h
  obtain ⟨v, hv, k⟩ := holds_on_the_data_are_crossed [H]
  exact ⟨⟨v, k⟩, fun x => (hv x).trans (hH x).symm⟩

/-- the same lines in the marks: any two runs for one hold leave one form -/
theorem its_run_leaves_one_form {u : List (Name (n + 1) 2)} {v v' : DataRun n} (h : ∀ x : Settled' n, data (crossed v.lines x) = data (crossed u x)) (h' : ∀ x : Settled' n, data (crossed v'.lines x) = data (crossed u x))
    (x : Settled' n) : crossed v.lines x = crossed v'.lines x := two_runs_that_do_one_thing_leave_one_form v v' (fun x => (h x).trans (h' x).symm) x

theorem runs_of_own_lines (l : List (Fin (n + 1))) (hl : l.Nodup) (p : Fin (n + 1) → Out) : runs (twoMovers n) (l.map Sum.inl) p = fun r => if r ∈ l then on (p r) else p r := by
  induction l generalizing p with
  | nil => rfl
  | cons q l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, show (Sum.inl q :: l.map Sum.inl : List (Name (n + 1) 2)) = [Sum.inl q] ++ l.map Sum.inl from rfl, runs_append, ih hl.2]
    funext r
    show (if r ∈ l then on (Function.update p q (on (p q)) r) else Function.update p q (on (p q)) r) = _
    by_cases c : r = q
    · subst c; simp [hl.1]
    · simp [c]

/-- **3. The condition is needed.** Every ring's own line crossed once does nothing to the data, so it is a hold of the data. And it leaves another form, from every form there is -/
theorem the_condition_is_needed (n : ℕ) : (∀ x : Settled' n, data (crossed (everyLine n) x) = data x) ∧ APFSib.EveryContext.IsHold (onTheData n) (crossed (everyLine n)) ∧
    ∀ x : Settled' n, crossed (everyLine n) x ≠ x := by
  have o : ∀ x : Settled' n, outOf (crossed (everyLine n) x).1 = fun r => on (outOf x.1 r) := fun x => by
    rw [outOf_crossed, everyLine, runs_of_own_lines _ (List.nodup_finRange _)]; simp
  have one : ∀ p : Out, ph (on p).1 (on p).2 = Complex.I * ph p.1 p.2 := fun p => by simpa using ph_on 1 p
  have d : ∀ x : Settled' n, data (crossed (everyLine n) x) = data x := fun x => phases_tell _ _ (funext fun r => by
    rw [phases_data, phases_data, o]
    simp only [one, star_mul']
    have : star Complex.I * Complex.I = 1 := by simp
    linear_combination (star (ph (outOf x.1 0).1 (outOf x.1 0).2) * ph (outOf x.1 r.succ).1 (outOf x.1 r.succ).2) * this)
  refine ⟨d, is_a_hold (w := []) fun x => d x, fun x h => ?_⟩
  have g : on (outOf x.1 0) = outOf x.1 0 := by rw [← congrFun (o x) 0, h]
  have t : ∀ p : Out, on p ≠ p := by intro ⟨a, b⟩; cases a <;> cases b <;> simp [on]
  exact t _ g

/-- **4. The whole run is the unit.** The line that changes over the reference and the first data ring is no run by itself, and no hold of the data -/
theorem the_first_line_alone_is_no_run (hn : 0 < n) : (¬ ∀ x : Settled' n, refOf (crossed [changeOver n] x) = refOf x) ∧ ¬ APFSib.EveryContext.IsHold (onTheData n) (crossed [changeOver n]) := by
  have at0 : ∀ x : Settled' n, refOf (crossed [changeOver n] x) = outOf x.1 1 := fun x => by
    rw [refOf, outOf_crossed]
    show outOf x.1 (twoMovers n 1 0) = _
    simp [twoMovers]
  have ne : (1 : Fin (n + 1)) ≠ 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact one_ne_zero
  have no : ¬ ∃ k : ℕ, ∀ x : Settled' n, refOf (crossed [changeOver n] x) = on^[k] (refOf x) := by
    rintro ⟨k, hk⟩
    have k0 : ∀ p : Fin (n + 1) → Out, p 1 = on^[k] (p 0) := fun p => by have := hk (restAt p); rwa [at0, refOf, outOf_restAt] at this
    have k1 := k0 fun _ => (false, false)
    have k2 := k0 (Function.update (fun _ => (false, false)) 1 (true, true))
    rw [Function.update_self, Function.update_of_ne ne.symm, ← k1] at k2
    simp at k2
  exact ⟨fun h => no ⟨0, h⟩, fun h => no ((a_hold_of_the_data_exactly_when_the_reference_comes_back_turned _).1 h)⟩

theorem the_exchange_is_a_run (x : Settled' 2) : data (crossed theExchange.lines x) = fun q => data x (Equiv.swap 0 1 q.1, q.2) := by
  refine phases_tell _ _ (funext fun r => ?_)
  rw [phases_data, outOf_crossed]
  show star (ph (outOf x.1 (twoMovers 2 1 (twoMovers 2 0 0))).1 (outOf x.1 (twoMovers 2 1 (twoMovers 2 0 0))).2) * ph (outOf x.1 (twoMovers 2 1 (twoMovers 2 0 r.succ))).1 (outOf x.1 (twoMovers 2 1 (twoMovers 2 0 r.succ))).2 = _
  have a : twoMovers 2 1 (twoMovers 2 0 0) = 0 := by decide
  have b : ∀ r : Fin 2, twoMovers 2 1 (twoMovers 2 0 r.succ) = (Equiv.swap (0 : Fin 2) 1 r).succ := by decide
  rw [a, b, ← phases_data]; rfl

end APFSib.DrawnOccupant
