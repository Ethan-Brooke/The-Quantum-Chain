/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 294, 2026-11-29; not gated, not reviewed)
name: APFProc_if_the_instruments_offered_include_a_turn_and_a_balanced_quarter_turn_at_each_situation_the_realized_channels_meet_the_step_laws_and_every_unitary_is_approached
title: If the instruments offered include, at each situation, a turn instrument whose branches turn about the third axis and end where it began, one of them by a turn that never comes back, and a quarter-turn instrument whose successes, of weight at least q, are D α Q D β with Q balanced and β one or minus one and whose misses are D γ, each branch ending where it ends, then the channels realized meet the step laws; so every unitary is approached by a process that runs on those instruments
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 10:15 Pacific: "Let's return to our work proceed as advised"; this
 seat's MSG_224 of 10:07 (piece 3 next, the clean gadget and the quarter word as instruments on the carrier). This
 seat's RULING of 08:27, piece 3. Def_APFProc_AProcessAsATreeOfInstrumentStepsItsChannelAndTheChannelsRealizedFromASituation (this pass); the step laws, approached_meets_the_laws and
 every_unitary_approached_by_members (pass 292, row 140).
status: Theorems about two by two complex matrices, processes as trees of instrument steps, and the instruments
 offered as hypotheses. No world is named.
statement: in words.
 1. (realized_meets_the_step_laws) Let the instruments offered I meet two conditions. (a) At each situation s, I s
    holds an instrument whose n branches have weights w, at least nought and summing to one, and operators D (u j)
    with u j of length one, every branch ending at s, with one branch j0 of weight above nought and below one whose
    turn never comes back. (b) For one q above nought, at each situation s there is a balanced quarter turn Q
    (unitary, both first-row entries of squared length one half) and I s holds an instrument with m success branches
    of weights wS, operators D (α j) Q D (β j) (α of length one, β one or minus one) ending at sS j, and m' miss
    branches of weights wM, operators D (γ j) (γ of length one) ending at sM j, the weights at least nought, the
    successes weighing at least q, all summing to one. Then the channels realized meet the step laws: doing nothing
    is the process done, and each law's instrument is a step of the instrument offered.
 2. (every_unitary_is_approached_by_a_process_that_runs) So for every situation s, every unitary A and every ε above
    nought, some process that runs from s on the instruments offered has a channel ε-near A's (pass 292's
    every_unitary_approached_by_members on the realized sets).
note: This is the join of piece 3 with the work of piece 1: what is left of piece 3 is that the one world, under the
 condition of 09:50 and the starts of call 69, offers at each situation instruments of the two forms of 1. That is
 Sib's typed branches of the clean gadget and of the quarter word (calls 67 and 70), this seat's coins (row 141), and
 the identification of places by even steps (Sib's MSG_218). Not typed here: any of those. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Definitions.Def_APFProc_AProcessAsATreeOfInstrumentStepsItsChannelAndTheChannelsRealizedFromASituation
import Theorems.Thm_APFProc_under_the_laws_of_a_turn_that_never_comes_back_and_a_balanced_quarter_turn_with_retries_every_unitary_channel_is_in_every_set

set_option autoImplicit false
open Matrix APFSib.Steering

namespace APFProc.Trees
open APFProc.Channels

/-- If the instruments offered include, at each situation, a turn instrument whose branches turn about the third axis
and end where it began, one of them by a turn that never comes back, and a quarter-turn instrument whose successes
are D α Q D β and whose misses are D γ, each branch ending where it ends, then the realized channels meet the step
laws. -/
theorem realized_meets_the_step_laws {S : Type} (I : S → Set (Instr S))
    (hturn : ∀ s, ∃ (n : ℕ) (w : Fin n → ℝ) (u : Fin n → ℂ) (j0 : Fin n),
      (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, ‖u j‖ = 1) ∧ 0 < w j0 ∧ w j0 < 1 ∧
      (∀ m : ℕ, 0 < m → u j0 ^ m ≠ 1) ∧ (⟨n, w, fun j => D (u j), fun _ => s⟩ : Instr S) ∈ I s)
    (q : ℝ) (hq : 0 < q)
    (hquarter : ∀ s, ∃ Q : M2, Qᴴ * Q = 1 ∧ Complex.normSq (Q 0 0) = 1 / 2 ∧ Complex.normSq (Q 0 1) = 1 / 2 ∧
      ∃ (m : ℕ) (wS : Fin m → ℝ) (α β : Fin m → ℂ) (sS : Fin m → S)
        (m' : ℕ) (wM : Fin m' → ℝ) (γ : Fin m' → ℂ) (sM : Fin m' → S),
        (∀ j, 0 ≤ wS j) ∧ (∀ j, 0 ≤ wM j) ∧ q ≤ ∑ j, wS j ∧ ∑ j, wS j + ∑ j, wM j = 1 ∧
        (∀ j, ‖α j‖ = 1) ∧ (∀ j, β j = 1 ∨ β j = -1) ∧ (∀ j, ‖γ j‖ = 1) ∧
        (⟨m + m', Fin.append wS wM, Fin.append (fun j => D (α j) * Q * D (β j)) (fun j => D (γ j)),
          Fin.append sS sM⟩ : Instr S) ∈ I s) :
    Nonempty (StepLaws (Realized I)) := by
  refine ⟨{ id_mem := ?_, turn := ?_, q := q, q_pos := hq, quarter := ?_ }⟩
  · intro s
    exact ⟨.done, .done s, rfl⟩
  · intro s
    obtain ⟨n, w, u, j0, hw0, hws, hu, h0, h1, hfree, hI⟩ := hturn s
    refine ⟨n, w, u, j0, hw0, hws, hu, h0, h1, hfree, fun Ψ hΨ => ?_⟩
    choose p hp hpa using hΨ
    refine ⟨.step n w (fun j => D (u j)) p, .step s _ hI p hp, ?_⟩
    funext ρ
    rw [act_step]
    simp only [hpa]
  · intro s
    obtain ⟨Q, hQ, h0, h1, m, wS, α, β, sS, m', wM, γ, sM, hwS, hwM, hqS, hsum, hα, hβ, hγ, hI⟩ := hquarter s
    refine ⟨Q, hQ, h0, h1, m, wS, α, β, sS, m', wM, γ, sM, hwS, hwM, hqS, hsum, hα, hβ, hγ,
      fun ΨS ΨM hS hM => ?_⟩
    choose pS hpS hpSa using hS
    choose pM hpM hpMa using hM
    refine ⟨.step (m + m') (Fin.append wS wM) (Fin.append (fun j => D (α j) * Q * D (β j)) (fun j => D (γ j)))
      (Fin.append pS pM), .step s _ hI (Fin.append pS pM) ?_, ?_⟩
    · intro j
      refine Fin.addCases (motive := fun j => Runs I (Fin.append sS sM j) (Fin.append pS pM j)) ?_ ?_ j
      · intro i
        simp only [Fin.append_left]
        exact hpS i
      · intro i
        simp only [Fin.append_right]
        exact hpM i
    · funext ρ
      rw [act_step, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, hpSa, hpMa]

/-- So, with such instruments offered, for every situation s, every unitary A and every ε above nought, some process
that runs from s on the offered instruments has a channel ε-near A's. -/
theorem every_unitary_is_approached_by_a_process_that_runs {S : Type} (I : S → Set (Instr S))
    (hturn : ∀ s, ∃ (n : ℕ) (w : Fin n → ℝ) (u : Fin n → ℂ) (j0 : Fin n),
      (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, ‖u j‖ = 1) ∧ 0 < w j0 ∧ w j0 < 1 ∧
      (∀ m : ℕ, 0 < m → u j0 ^ m ≠ 1) ∧ (⟨n, w, fun j => D (u j), fun _ => s⟩ : Instr S) ∈ I s)
    (q : ℝ) (hq : 0 < q)
    (hquarter : ∀ s, ∃ Q : M2, Qᴴ * Q = 1 ∧ Complex.normSq (Q 0 0) = 1 / 2 ∧ Complex.normSq (Q 0 1) = 1 / 2 ∧
      ∃ (m : ℕ) (wS : Fin m → ℝ) (α β : Fin m → ℂ) (sS : Fin m → S)
        (m' : ℕ) (wM : Fin m' → ℝ) (γ : Fin m' → ℂ) (sM : Fin m' → S),
        (∀ j, 0 ≤ wS j) ∧ (∀ j, 0 ≤ wM j) ∧ q ≤ ∑ j, wS j ∧ ∑ j, wS j + ∑ j, wM j = 1 ∧
        (∀ j, ‖α j‖ = 1) ∧ (∀ j, β j = 1 ∨ β j = -1) ∧ (∀ j, ‖γ j‖ = 1) ∧
        (⟨m + m', Fin.append wS wM, Fin.append (fun j => D (α j) * Q * D (β j)) (fun j => D (γ j)),
          Fin.append sS sM⟩ : Instr S) ∈ I s)
    (s : S) (A : M2) (hA : Aᴴ * A = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : Proc, Runs I s p ∧ NearC ε (act p) (ad A) := by
  obtain ⟨L⟩ := realized_meets_the_step_laws I hturn q hq hquarter
  obtain ⟨Ψ, ⟨p, hp, rfl⟩, hn⟩ := every_unitary_approached_by_members L s A hA ε hε
  exact ⟨p, hp, hn⟩

end APFProc.Trees
