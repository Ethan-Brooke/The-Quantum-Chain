/-
APF Foundation Ledger — private research, Seeker 185
name: APFSeeker_one_gate_changing_on_the_fourth_rising_update_identifies_E4_and_all_first_arrivals
title: One change on a rising input identifies the wiring and all first arrivals
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The checked binary classification of pass 184, with first arrivals transported through gate permutations and arbitrary phases.
statement: The only schedules in the stated class are four throughout and three on a rise with four on a fall. A change at just one port from three to four on the first rise selects E4 and the constant schedule.
-/
import Theorems.Thm_APFSeeker_a_half_turn_gives_the_same_arrival_times_two_knocks_apart
import Theorems.Thm_APFSeeker_equal_arrival_times_on_the_driven_cycle_force_E4_among_binary_eights

set_option autoImplicit false

namespace Seeker.Time185
open APFSib.EightMarks

open Seeker.Force184

theorem e4Clock (h : Fin 4 → Fin 8 → Bool) (a : Halves e4Net h)
    (c : Fin 4) (t : ℕ) : run e4Net (inputAt (c+1)) (h c) t = h (c+1) ↔ 4 ≤ t := by
  have hw : Halves e4Net Wide184.held := by
    refine ⟨?_, fun i => ⟨4,(fourUpdates i 4).mpr le_rfl⟩,3,by decide,by decide⟩
    intro i
    fin_cases i <;> decide +kernel
  obtain ⟨d,hi,hd⟩ := e4_has_exactly_four_held_states _ _ (a.1 c)
  change h c = Wide184.held d at hd
  have flip (i : Fin 4) : inputAt (i+1) = !inputAt i := by fin_cases i <;> decide
  have same : inputAt (c+1) = inputAt (d+1) := by rw [flip,hi,flip]
  rw [← rests _ _ a c t,hd,same,rests _ _ hw d t,fourUpdates]

/-- The binary class has only these two schedules for the first arrivals. -/
theorem rates (w : Net 8) (hc : binary w) (h : Fin 4 → Fin 8 → Bool)
    (p q : Fin 8) (a : Halves w h) (b : ReadByTwo h p q) (r : QuarterTurns h p q)
    (s : HalfTurn w h) :
    ((∃ τ : Equiv.Perm (Fin 8), relabelNet τ w = e4Net) ∧
      ∀ c t, run w (inputAt (c+1)) (h c) t = h (c+1) ↔ 4 ≤ t) ∨
    ((∃ τ : Equiv.Perm (Fin 8), relabelNet τ w = Extra184.other) ∧
      ∀ c t, run w (inputAt (c+1)) (h c) t = h (c+1) ↔ (if inputAt c then 4 else 3) ≤ t) := by
  have changeNames (τ : Equiv.Perm (Fin 8)) (c : Fin 4) (t : ℕ) :
      run w (inputAt (c+1)) (h c) t = h (c+1) ↔
      run (relabelNet τ w) (inputAt (c+1)) (h c ∘ τ.symm) t = h (c+1) ∘ τ.symm := by
    rw [run_relabel]
    refine ⟨fun e => by rw [e],fun e => ?_⟩
    funext i
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using congrFun e (τ i)
  rcases classify checked w hc h p q a b r s with ⟨τ,e⟩ | ⟨τ,e,he⟩
  · refine Or.inl ⟨⟨τ,e⟩,?_⟩
    intro c t
    have ha := halves_relabel τ w h a
    rw [e] at ha
    rw [changeNames τ,e]
    exact e4Clock _ ha c t
  · refine Or.inr ⟨⟨τ,e⟩,?_⟩
    intro c t
    rw [changeNames τ,e,he,he,otherUpdates]

/-- A single rising knock with one changing bit from update three to four suffices.
    No identification of the hidden gates is required. -/
theorem oneChange (w : Net 8) (hc : binary w) (h : Fin 4 → Fin 8 → Bool)
    (p q : Fin 8) (a : Halves w h) (b : ReadByTwo h p q) (r : QuarterTurns h p q)
    (s : HalfTurn w h) (i : Fin 8)
    (late : run w (inputAt 1) (h 0) 3 i ≠ run w (inputAt 1) (h 0) 4 i) :
    (∃ τ : Equiv.Perm (Fin 8), relabelNet τ w = e4Net) ∧
      ∀ c t, run w (inputAt (c+1)) (h c) t = h (c+1) ↔ 4 ≤ t := by
  rcases rates w hc h p q a b r s with ok | ⟨_,early⟩
  · exact ok
  · have h3 := (early 0 3).mpr (by decide)
    have h4 := (early 0 4).mpr (by decide)
    exact False.elim (late (congrFun (h3.trans h4.symm) i))

end Seeker.Time185
