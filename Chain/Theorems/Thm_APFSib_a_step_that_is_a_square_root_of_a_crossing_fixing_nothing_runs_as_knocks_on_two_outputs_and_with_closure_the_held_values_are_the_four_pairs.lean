/-
APF Foundation Ledger — theorem node (Sib, counting pass 10, 2026-12-11; not gated, not reviewed)
name: APFSib_a_step_that_is_a_square_root_of_a_crossing_fixing_nothing_runs_as_knocks_on_two_outputs_and_with_closure_the_held_values_are_the_four_pairs
title: A step that is a square root of a crossing fixing nothing runs as knocks on two outputs, and with closure the held values are the four pairs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 08:56 ("try harder"), on pass 9's finding that two outputs need least
 memory. Built on the master's knock (record 122). Read beside call 43 as ruled (record 127): "the held values of a
 place are the four pairs of BF, and the knock is its square root of negation".
status: PROVED (standard axioms). Of any type of held values, any step and any crossing; no size is assumed.
statement: (1) If a crossing is its own undoing and fixes no value, and the step done twice is the crossing, then
 the run from any value reaches exactly four values, and reading them as pairs carries the step to the knock.
 (2) If moreover every held value is reached by the run from one value (closure), the held values are the four
 pairs and the step is the knock. (3) The knock is such a step. (4) A memory by thirds beside the clock has no
 crossing whose square root is its step.
note: What it does to pass 9. No least memory is needed. Two outputs follow, on every run and of any size of held
 values, from the second clause of call 43 alone (the knock is a square root of negation) with the law of crossing
 read as: no held value is its own crossing (the reason Varela's third value is not a hold, builder pass 430). So
 call 43's first clause (the four pairs) is a theorem of its second, per run (item 1), and with closure for the whole
 (item 2), and record 122's two outputs with it; pass 9's thirds fail item 4. Corrected 2026-12-11 (pass 12): closure
 is the one-ring case, not B06's "and nothing else", which is said of the price; the chain should cite item 1. What stays: the square root of
 negation is ruled (call 43; Spencer-Brown's imaginary value), not derived; halves is that clause, said of the step.
 This seat does not move the count.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper5_K2_AHoldIsARunOfKnocksTheKnockOnAPlacesTwoOutputsDoneSomeNumberOfTimes
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Function.Iterate

set_option autoImplicit false

namespace APFSib.SquareRoot

open APFPaper5.K2.RunOfKnocks

variable {H : Type} (S C : H → H)

/-- The four values a run reaches from `a`, when the step is a square root of a crossing that fixes nothing, are
four different values, and the step carries them round in a ring. -/
theorem the_four_values_of_a_run_are_different_and_the_step_rings_them
    (hC2 : ∀ h, C (C h) = h) (hCfree : ∀ h, C h ≠ h) (hS : ∀ h, S (S h) = C h) (a : H) :
    S (S (S (S a))) = a ∧
    a ≠ S a ∧ a ≠ S (S a) ∧ a ≠ S (S (S a)) ∧ S a ≠ S (S a) ∧ S a ≠ S (S (S a)) ∧
      S (S a) ≠ S (S (S a)) := by
  have hc : S (S a) = C a := hS a
  have hd : S (S (S a)) = C (S a) := hS (S a)
  have h4 : S (S (S (S a))) = a := by rw [hS (S (S a)), hc, hC2]
  have hac : a ≠ S (S a) := by rw [hc]; exact fun h => hCfree a h.symm
  have hbd : S a ≠ S (S (S a)) := by rw [hd]; exact fun h => hCfree (S a) h.symm
  have hab : a ≠ S a := fun h => hac (by rw [← h, ← h])
  refine ⟨h4, hab, hac, ?_, ?_, hbd, ?_⟩
  · intro h; apply hab
    calc a = S (S (S (S a))) := h4.symm
      _ = S a := by rw [← h]
  · intro h; apply hbd
    calc S a = S (S a) := h
      _ = S (S (S a)) := congrArg S h
  · intro h; apply hac
    calc a = S (S (S (S a))) := h4.symm
      _ = S (S (S a)) := (congrArg S h).symm
      _ = S (S a) := h.symm

/-- **1. Every run of a step that is a square root of a crossing fixing nothing is a run of knocks on two outputs.**
For any value, the values its run reaches are exactly four, and reading them as pairs carries the step to the knock. -/
theorem every_run_of_a_square_root_of_a_crossing_that_fixes_nothing_is_a_run_of_knocks_on_two_outputs
    (hC2 : ∀ h, C (C h) = h) (hCfree : ∀ h, C h ≠ h) (hS : ∀ h, S (S h) = C h) (a : H) :
    ∃ g : Bool × Bool → H, Function.Injective g ∧ g (false, false) = a ∧ (∀ p, g (knock p) = S (g p)) ∧
      ∀ n : ℕ, ∃ p, S^[n] a = g p := by
  obtain ⟨h4, hab, hac, had, hbc, hbd, hcd⟩ :=
    the_four_values_of_a_run_are_different_and_the_step_rings_them S C hC2 hCfree hS a
  let g : Bool × Bool → H := fun p =>
    match p with
    | (false, false) => a
    | (true, false) => S a
    | (true, true) => S (S a)
    | (false, true) => S (S (S a))
  refine ⟨g, ?_, rfl, ?_, ?_⟩
  · rintro ⟨p1, p2⟩ ⟨q1, q2⟩ h
    cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> simp only [g] at h <;>
      first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
  · rintro ⟨p1, p2⟩
    cases p1 <;> cases p2 <;> (simp only [g, knock, Bool.not_false, Bool.not_true]; try exact h4.symm)
  · intro n
    induction n with
    | zero => exact ⟨(false, false), rfl⟩
    | succ n ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨knock p, ?_⟩
      rw [Function.iterate_succ_apply', hp]
      rcases p with ⟨p1, p2⟩
      cases p1 <;> cases p2 <;> (simp only [g, knock, Bool.not_false, Bool.not_true]; try exact h4)

/-- **2. With closure (every held value is reached by the run from one value), the held values are the four pairs,
and the step is the knock.** -/
theorem with_closure_the_held_values_are_the_four_pairs_and_the_step_is_the_knock
    (hC2 : ∀ h, C (C h) = h) (hCfree : ∀ h, C h ≠ h) (hS : ∀ h, S (S h) = C h) (a : H)
    (hclos : ∀ h, ∃ n : ℕ, S^[n] a = h) :
    ∃ e : H ≃ Bool × Bool, ∀ h, e (S h) = knock (e h) := by
  obtain ⟨g, hinj, -, hk, hreach⟩ :=
    every_run_of_a_square_root_of_a_crossing_that_fixes_nothing_is_a_run_of_knocks_on_two_outputs S C hC2 hCfree hS a
  have hsurj : Function.Surjective g := by
    intro h
    obtain ⟨n, rfl⟩ := hclos h
    obtain ⟨p, hp⟩ := hreach n
    exact ⟨p, hp.symm⟩
  let e := (Equiv.ofBijective g ⟨hinj, hsurj⟩).symm
  refine ⟨e, fun h => ?_⟩
  apply (Equiv.ofBijective g ⟨hinj, hsurj⟩).injective
  show g (e (S h)) = g (knock (e h))
  rw [hk]
  have h1 : g (e (S h)) = S h := (Equiv.ofBijective g ⟨hinj, hsurj⟩).apply_symm_apply (S h)
  have h2 : g (e h) = h := (Equiv.ofBijective g ⟨hinj, hsurj⟩).apply_symm_apply h
  rw [h1, h2]

/-- **3. The knock is such a step:** two knocks are the crossing of both outputs, which is its own undoing and fixes
no pair. -/
theorem the_knock_is_a_square_root_of_a_crossing_that_fixes_nothing :
    (∀ p : Bool × Bool, knock (knock p) = (!p.1, !p.2)) ∧
    (∀ p : Bool × Bool, ((!(!p.1)), (!(!p.2))) = p) ∧ (∀ p : Bool × Bool, (!p.1, !p.2) ≠ p) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨a, b⟩ <;> cases a <;> cases b <;> decide

/-- **4. A memory stepping by thirds beside the clock has no such crossing:** for the step on (clock, a value mod 3)
that crosses the clock and adds one, no crossing that is its own undoing and fixes nothing is the step done twice. -/
theorem a_memory_by_thirds_beside_the_clock_has_no_crossing_whose_square_root_is_its_step :
    ¬ ∃ Cr : Bool × Fin 3 → Bool × Fin 3, (∀ h, Cr (Cr h) = h) ∧ (∀ h, Cr h ≠ h) ∧
      ∀ h : Bool × Fin 3, (fun q : Bool × Fin 3 => (!q.1, q.2 + 1)) ((fun q : Bool × Fin 3 => (!q.1, q.2 + 1)) h) = Cr h := by
  rintro ⟨Cr, hC2, -, hS⟩
  have := hC2 (false, 0)
  rw [← hS (false, 0), ← hS] at this
  revert this; decide

end APFSib.SquareRoot
