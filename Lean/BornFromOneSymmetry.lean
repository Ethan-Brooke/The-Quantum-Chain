/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import LongRun
import Fair

/-!
**Born's rule from one symmetry, and back.**
The symmetry: outcomes with which the same is left come equally often. "The same is left" means that no later comparison tells them apart. It is said of what has been recorded so far, whatever is asked later. Nothing is said of squares, of amplitudes or of chance, and it isn't put in that any frequency settles.
1. From it every frequency settles, and each outcome comes as often as Born's rule says (`born`), and for one question that is `tr (ρ A)` (`one_question`).
2. The other way round it holds too: where each outcome comes as often as Born's rule says, the symmetry holds (`and_back`). So the two are one (`just_when`).
3. With twice the amplitude an outcome comes four times as often (`four_times_in_five`).
4. There is a series of outcomes for every experiment at once that has it (`it_can_be_had`).
5. The machine doesn't force it: any string of outcomes that can come at all does come, of some string of orders (`the_machine_lets_any_string_come`).
-/
set_option autoImplicit false
open Matrix Complex Filter Topology
open scoped ComplexOrder

namespace Minimal.OneSymmetry
open Simple (Bits turn Step step steps score self done zs z val Ms Joined share ρ A)
variable {n : ℕ} {m : ℕ → ℕ} {σ : ∀ n, Fin (m n) → Equiv.Perm (Fin n)}

variable (σ) in
/-- **outcomes with which the same is left come equally often,** but for a difference that goes to nought -/
def EquallyOften (comes : ∀ {n : ℕ} {T : Trial n}, Asked σ T → ℕ → T.ι) : Prop :=
  ∀ {n n' : ℕ} {T' T : Trial n} {U' U : Trial n'} {a' : Asked σ T'} {a : Asked σ T} {b' : Asked σ U'} {b : Asked σ U} {π : T'.ι → T.ι} {π' : U'.ι → U.ι} (β : T.ι ≃ U.ι),
    Through σ a' a π → Through σ b' b π' → Alike T U β →
      ∀ i, Tendsto (fun M => LongRun.soFar (fun j => π (comes a' j)) i M - LongRun.soFar (fun j => π' (comes b' j)) (β i) M) atTop (𝓝 0)

variable (σ) in
/-- **Born's rule:** in every experiment each outcome comes, in the long run, as often as its weight says -/
def Born (comes : ∀ {n : ℕ} {T : Trial n}, Asked σ T → ℕ → T.ι) : Prop :=
  ∀ {n : ℕ} {T : Trial n} (a : Asked σ T) (i : T.ι), RateOf (comes a) i (shareOf T i)

/-- **Born's rule from one symmetry** -/
theorem born (hσ : ∀ n, Joined (σ n)) (comes : ∀ {n : ℕ} {T : Trial n}, Asked σ T → ℕ → T.ι) (h : EquallyOften σ comes) : Born σ comes :=
  fun {_ _} a i => LongRun.every_rate (⟨comes, h⟩ : LongRun.OneClause σ) hσ a i

/-- **One question: as quantum theory says.** Do any runs that keep the table, and ask which group. Each answer is some runs merged, and it comes, in the long run, as often as `tr (ρ A)` says -/
theorem one_question (hσ : ∀ n, Joined (σ n)) (comes : ∀ {n : ℕ} {T : Trial n}, Asked σ T → ℕ → T.ι) (h : EquallyOften σ comes)
    (H : List (Bits n)) (live : self H ≠ 0) {κ : Type} [Fintype κ] (γ : Fin n → κ) (S : List (List (Step n (m n)))) (c : ℕ) (hc : 1 ≤ c) (hS : KeepsTheTable σ S c) :
    ∃ E : κ → List (List (Step n (m n))), (∀ k G, group γ k (done (σ n) S G) = done (σ n) (E k) G) ∧
      ∀ k, RateOf (fun j => (comes (.next (.start H live) (fun _ => κ) (fun _ => γ) (fun _ => S) c hc fun _ => hS) j).2) k (ρ [H] * A (σ n) (4 * c ^ 2) [E k]).trace.re := by
  obtain ⟨v, e⟩ := LongRun.to_the_old (⟨comes, h⟩ : LongRun.OneClause σ) hσ
  have q := v.as_quantum_theory_says hσ H live γ S c hc hS
  rw [e] at q; exact q

/-- **and back** -/
theorem and_back (comes : ∀ {n : ℕ} {T : Trial n}, Asked σ T → ℕ → T.ι) (h : Born σ comes) : EquallyOften σ comes := by
  classical
  intro n n' T' T U' U a' a b' b π π' β t t' al i
  have e := (rates_under (h a') π i).sub (rates_under (h b') π' (β i))
  rw [share_through σ t i, share_through σ t' (β i), share_alike β al i, sub_self] at e
  refine e.congr fun M => ?_
  unfold LongRun.soFar; congr!

/-- **the two are one** -/
theorem just_when (hσ : ∀ n, Joined (σ n)) (comes : ∀ {n : ℕ} {T : Trial n}, Asked σ T → ℕ → T.ι) : EquallyOften σ comes ↔ Born σ comes := ⟨born hσ comes, and_back comes⟩

/-- **The example of the article.** Two outcomes, one of them left with twice the amplitude of the other. The first comes four times in five, and the other once -/
theorem four_times_in_five (hσ : ∀ n, Joined (σ n)) (comes : ∀ {n : ℕ} {T : Trial n}, Asked σ T → ℕ → T.ι) (h : EquallyOften σ comes) {T : Trial n} (a : Asked σ T) (A B : T.ι) (ne : A ≠ B) (two : ∀ i, i = A ∨ i = B)
    (twice : self (T.left A) = 4 * self (T.left B)) (some_left : self (T.left B) ≠ 0) : RateOf (comes a) A (4 / 5) ∧ RateOf (comes a) B (1 / 5) := by
  classical
  have all : (Finset.univ : Finset T.ι) = {A, B} := by ext i; simpa using two i
  have b0 : (self (T.left B) : ℝ) ≠ 0 := by exact_mod_cast some_left
  have tot : ∑ j, (self (T.left j) : ℝ) = 5 * self (T.left B) := by rw [all, Finset.sum_pair ne, twice]; push_cast; ring
  refine ⟨?_, ?_⟩
  · have := born hσ comes h a A
    rwa [show shareOf T A = 4 / 5 by unfold shareOf; rw [tot, twice]; push_cast; field_simp] at this
  · have := born hσ comes h a B
    rwa [show shareOf T B = 1 / 5 by unfold shareOf; rw [tot]; field_simp] at this

/-- **It can be had,** for every experiment at once -/
theorem it_can_be_had : ∃ comes : ∀ {n : ℕ} {T : Trial n}, Asked σ T → ℕ → T.ι, EquallyOften σ comes := by
  obtain ⟨w, -⟩ := there_is_a_fair_one (σ := σ)
  exact ⟨w.goesRound.comes, w.goesRound.asOften⟩

/-- **The machine doesn't force it** -/
theorem the_machine_lets_any_string_come {T : Trial n} (a : Asked σ T) (s : ℕ → T.ι) (can : ∀ j, self (T.left (s j)) ≠ 0) : ∃ o : ℕ → Order T, ∀ j, firstOf σ a (o j) = s j := any_string_can_come a s can

end Minimal.OneSymmetry
#print axioms Minimal.OneSymmetry.born
#print axioms Minimal.OneSymmetry.one_question
#print axioms Minimal.OneSymmetry.just_when
#print axioms Minimal.OneSymmetry.four_times_in_five
#print axioms Minimal.OneSymmetry.it_can_be_had
