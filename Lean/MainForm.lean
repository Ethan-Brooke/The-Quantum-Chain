/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MainPaper
import NothingLeftOut
import EveryTrial

/-!
**The form of quantum theory on the page,** gathered as `theorem12` to `theorem25`. (The numbers are those of the names `MainPaper.theoremN`, and not those of the article.) They name what is proved in the files imported here.
Throughout, the page has movers that together make every exchange of its rings (`Movers`).
-/

set_option autoImplicit false

open Matrix Complex
open scoped ComplexOrder

namespace MainPaper

open Minimal Minimal.Stages
open Simple (Bits turn Step steps self done val)

variable {n : ℕ}

/-- **The bill of a trial.** (a) Every reading is there to begin with, and every run can be done by lines of the page, with nothing recorded. (b) The bill of a trial is `n` and the score, and no line of it is stopped.
(c) A score is from `-n` to `n`, and is `n` only when the run leaves the very reading that is tested for -/
theorem theorem12 [Movers] :
    ((∀ x : Reading n, ∃ P : Page n, P.book = ∅ ∧ P.reads = x) ∧
      ∀ (u : Stages.Run n) (P : Page n), P.book = ∅ → (left ((linesFor u).map .hold) P).reads = Stages.run u P.reads ∧ (left ((linesFor u).map .hold) P).book = ∅) ∧
    (∀ (e : Reading n) (u : Stages.Run n) (P : Page n), P.book = ∅ → Goes (trial (u ++ test e)) P ∧ ((left (trial (u ++ test e)) P).book.card : ℤ) = n + score e u P.reads) ∧
    ∀ (e : Reading n) (u : Stages.Run n) (x : Reading n), -(n : ℤ) ≤ score e u x ∧ score e u x ≤ n ∧ (score e u x = n ↔ Stages.run u x = e) := by
  refine ⟨⟨(clauses1 n).every_reading, linesFor_do⟩, fun e u P h => ?_, fun e u x => ?_⟩
  · obtain ⟨a, b, -⟩ := (closing_clauses.trials n).2 e u P h
    refine ⟨a, ?_⟩
    rw [b, ((clauses1 n).is_run e _).1, alikeAt_card, score]; ring
  · have c := alikeAt_card e (Stages.run u x)
    have full : (Finset.univ : Finset (Output n)).card = 2 * n := by simp [Fintype.card_prod, mul_comm]
    have le : (alikeAt e (Stages.run u x)).card ≤ 2 * n := full ▸ Finset.card_le_univ _
    rw [score]
    refine ⟨by omega, by omega, fun h => ?_, fun h => ?_⟩
    · have q : alikeAt e (Stages.run u x) = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega)
      funext a
      have o : ∀ b, side b (e a) = side b (Stages.run u x a) := fun b => (Finset.mem_filter.1 (show ((a, b) : Output n) ∈ alikeAt e (Stages.run u x) by rw [q]; exact Finset.mem_univ _)).2
      exact (Prod.ext (o false) (o true)).symm
    · have q : alikeAt e (Stages.run u x) = Finset.univ := by rw [h]; exact Finset.filter_true_of_mem fun _ _ => rfl
      rw [q, full] at c; omega

/-- **Numbers.** (a) The turn is `i`. (b) What a run leaves has the number that the run's matrix makes of the number before, and the matrix is unitary. (c) A score is half the real part of an inner product -/
theorem theorem13 [Movers] :
    (∀ p : Place, val (turn p) = I * val p) ∧ (∀ (u : Stages.Run n) (x : Reading n), Stages.vec (Stages.run u x) = mat1 u *ᵥ Stages.vec x ∧ (mat1 u)ᴴ * mat1 u = 1) ∧
    ∀ (e : Reading n) (u : Stages.Run n) (x : Reading n), (score e u x : ℝ) = (star (Stages.vec e) ⬝ᵥ mat1 u *ᵥ Stages.vec x).re / 2 :=
  ⟨val_on, fun u x => ⟨vec_run u x, mat1_unitary u⟩, score_eq⟩

/-- **Families add.** (a) Runs merged act on a family's number by the sum of their matrices, and the score of families is half the real part of an inner product. (b) Two families are scored alike by every test, after any runs merged, exactly when they have one number.
(c) A reading, and the same with every ring turned once, twice and three times, have together the number nothing. (d) Every vector of whole Gaussian numbers, doubled, is a family's number, and every such matrix, doubled, is that of some runs merged -/
theorem theorem15 [Movers] :
    ((∀ (S : Merged n) (P : Fam n), Stages.num (Stages.after S P) = mat S *ᵥ Stages.num P) ∧ ∀ (E : Fam n) (S : Merged n) (P : Fam n), (scores E S P : ℝ) = (star (Stages.num E) ⬝ᵥ mat S *ᵥ Stages.num P).re / 2) ∧
    (∀ P P' : Fam n, (∀ (E : Fam n) (S : Merged n), scores E S P = scores E S P') ↔ Stages.num P = Stages.num P') ∧
    (∀ x : Reading n, Stages.num [x, fun a => turn (x a), fun a => turn (turn (x a)), fun a => turn (turn (turn (x a)))] = 0) ∧
    (∀ z : Fin n → GaussianInt, ∃ P : Fam n, Stages.num P = fun r => 2 * (z r : ℂ)) ∧ ∀ G : Matrix (Fin n) (Fin n) GaussianInt, ∃ S : Merged n, mat S = (2 : ℂ) • G.map GaussianInt.toComplex := by
  refine ⟨⟨num_after, scores_eq⟩, fun P P' => ((clauses2 n).told P P').trans ((clauses2 n).number_tells P P').symm, fun x => ?_, Stages.every_number, every_doubled⟩
  funext a
  simp only [Stages.num, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Pi.add_apply, Pi.zero_apply, Stages.vec, val_on, add_zero]
  linear_combination (val (x a) + I * val (x a)) * I_mul_I

/-- **The square.** Let a number be given to every family, on any number of rings, that keeps the three conditions of `Counts`. (a) Then it is the family's size, times one fixed number. (b) If that number is not nought, every share is the same by it. (c) None of the three can be left out -/
theorem theorem17 [Movers] :
    (∀ Q : ∀ n : ℕ, List (Bits n) → ℝ, Counts (fun n => Movers.mv n) Q → (∀ (n : ℕ) (H : List (Bits n)), Q n H = Q 1 one * self H) ∧
      (Q 1 one ≠ 0 → ∀ (n N : ℕ) (E : Event n) (F : State n), (E.map fun S => (F.map fun H => Q n (Stages.after S H)).sum).sum / (N * (F.map (Q n)).sum) = Stages.share N E F)) ∧
    (∃ Q : ∀ n : ℕ, List (Bits n) → ℝ, (∀ (n : ℕ) (H : List (Bits n)), Q n H = ∑ r, Q 1 (atRing r H)) ∧ Q 1 [] = 0 ∧ ¬ ∃ k : ℝ, ∀ n H, Q n H = k * self H) ∧
    (∃ Q : ∀ n : ℕ, List (Bits n) → ℝ, (∀ n (S : List (List (Step n (Movers.many n)))) (c : ℕ) (H G : List (Bits n)), 1 ≤ c → KeepsTheTable (fun n => Movers.mv n) S c → ReadsAs c (done (Movers.mv n) S H) G → Q n H = Q n G) ∧
      Q 1 [] = 0 ∧ ¬ ∃ k : ℝ, ∀ n H, Q n H = k * self H) ∧
    ∃ Q : ∀ n : ℕ, List (Bits n) → ℝ, (∀ n (S : List (List (Step n (Movers.many n)))) (c : ℕ) (H G : List (Bits n)), 1 ≤ c → KeepsTheTable (fun n => Movers.mv n) S c → ReadsAs c (done (Movers.mv n) S H) G → Q n H = Q n G) ∧
      (∀ (n : ℕ) (H : List (Bits n)), Q n H = ∑ r, Q 1 (atRing r H)) ∧ ¬ ∃ k : ℝ, ∀ n H, Q n H = k * self H := by
  refine ⟨fun Q h => ⟨fun n H => the_square_is_forced _ joined Q h H, fun h1 n N E F => any_count_gives_the_share _ joined Q h h1 N E F⟩, without_the_runs, without_the_look _, fun n _ => n, fun _ _ _ _ _ _ _ _ => rfl, fun n H => by simp, ?_⟩
  rintro ⟨k, hk⟩
  have := hk 1 []; simp [self] at this

/-- **Shares.** (a) A live state has a density: positive, and of trace one. (b) A share is `tr (ρ A)`, where `A` goes by the event alone, and is positive. (c) What the event makes of the density is its share times the density of what it leaves -/
theorem theorem18 [Movers] :
    (∀ F : State n, Stages.Live F → (density F).PosSemidef ∧ (density F).trace = 1) ∧ (∀ (N : ℕ) (E : Event n) (F : State n), ((Stages.share N E F : ℝ) : ℂ) = (density F * asks N E).trace ∧ (asks N E).PosSemidef) ∧
    ∀ (N : ℕ) (E : Event n) (F : State n), act N E (density F) = ((Stages.share N E F : ℝ) : ℂ) • density (made E F) :=
  have q := Simple.the_simple_model (Movers.mv n) (joined n)
  ⟨q.states.1, q.shares, q.left⟩

/-- **The form of quantum theory.** On `n` rings, as near as one asks. (a) Every density matrix is come near to by states. (b) So is every measurement by events whose shares are exactly the whole together, for all live states at once. (c) So is every change of state that keeps the trace and is a sum of `K X K*`, by an event whose share is exactly the whole, for all live states at once -/
theorem theorem19 [Movers] {δ : ℝ} (hδ : 0 < δ) :
    (∀ D : Matrix (Fin n) (Fin n) ℂ, D.PosSemidef → D.trace = 1 → ∃ F : State n, Stages.Live F ∧ ∀ a b, ‖density F a b - D a b‖ < δ) ∧
    (∀ (k : ℕ) (B : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ), (∀ x, (B x).PosSemidef) → ∑ x, B x = 1 → ∃ (N : ℕ) (E : Fin (k + 1) → Event n), 1 ≤ N ∧
      (∀ F, Stages.Live F → ∑ x, Stages.share N (E x) F = 1) ∧ ∀ F, Stages.Live F → ∀ x, |Stages.share N (E x) F - (density F * B x).trace.re| < δ) ∧
    ∀ (r : ℕ) (K : Fin r → Matrix (Fin n) (Fin n) ℂ), ∑ i, (K i)ᴴ * K i = 1 → ∃ (N : ℕ) (E : Event n), 1 ≤ N ∧
      (∀ F, Stages.Live F → Stages.share N E F = 1) ∧ ∀ F, Stages.Live F → ∀ a b, ‖density (made E F) a b - (∑ i, K i * density F * (K i)ᴴ) a b‖ < δ :=
  have q := Simple.the_simple_model (Movers.mv n) (joined n)
  ⟨fun D h1 h2 => q.states.2 D h1 h2 δ hδ, fun k B h1 h2 => q.measurements k B h1 h2 δ hδ, fun r K h => q.channels r K h δ hδ⟩

/-- **K1 to K5 and the closing theorem.** Every clause of them, of this page -/
theorem theorem20 [Movers] {m : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (Clauses1 n ∧ Clauses2 n ∧ Clauses3 n ∧ Clauses4 m n ∧ ∀ (N : ℕ) (E : Event n), Clauses5 n N E) ∧ ClosingClauses :=
  ⟨(the_six_and_the_nine m n hm hn).1, (the_six_and_the_nine m n hm hn).2.1⟩

/-! ## Measured, mixed, and measured again -/

variable {k m M : ℕ} {σ : Fin m → Equiv.Perm (Fin k)} {θ : Fin M → Equiv.Perm (Fin (n + 1))} {way : Fin k → Fin n} {J : Fin m → Fin M}

/-- **Measured in turn.** Some of the rings are the ways, and there is a spare ring for each measurement. (a) Any number of measurements, with any runs between: one new record for each, which says its branch, and the ways go on as if nothing had been recorded.
(b) The whole bill of a launch is one for each measurement, one for each way, and the score. (c) Scored from whole bills, two in turn have the share that quantum theory gives them. (d) There is a page with room for it -/
theorem theorem22 :
    (∀ (_ : Fits σ θ way J) (Ts : List (Measured n k m)) (P : Page n), Ready way Ts P →
      (Minimal.run θ (Ts.flatMap (itsLines way J)) P).book = P.book ∪ (Ts.map itsRecord).toFinset ∧ (Minimal.run θ (Ts.flatMap (itsLines way J)) P).book.card = P.book.card + Ts.length ∧
      atWays way (Minimal.run θ (Ts.flatMap (itsLines way J)) P) = Ts.foldl (fun x T => steps σ T.run x) (atWays way P)) ∧
    (∀ (_ : Fits σ θ way J) (Ts : List (Measured n k m)) (P : Page n), Ready way Ts P → P.book = ∅ → ∀ e : Bits k,
      ((Minimal.run θ (launch way J Ts e) P).book.card : ℤ) = Ts.length + k + Simple.score e (Ts.foldl (fun x T => steps σ T.run x) (atWays way P))) ∧
    (∀ (_ : Fits σ θ way J) (r r' : Fin n) (b b' : Bool) (start : Bits k → Page n), (∀ h, atWays way (start h) = h) → (∀ h, (start h).book = ∅) →
      (∀ (h : Bits k) (u u' : List (Step k m)), Ready way [⟨u, r, b⟩, ⟨u', r', b'⟩] (start h)) → ∀ (S S' : List (List (Step k m))) (F : List (List (Bits k))) (N N' : ℕ),
      (((F.map fun H => ((done σ S' (done σ S H)).map fun e => (S'.map fun u' => (S.map fun u => (H.map fun h =>
        ((Minimal.run θ (launch way J [⟨u, r, b⟩, ⟨u', r', b'⟩] e) (start h)).book.card : ℤ) - 2 - k).sum).sum).sum).sum).sum : ℤ) : ℂ) / (N' * (N * ((F.map self).sum : ℤ))) =
        ((N' : ℂ)⁻¹ * (N : ℂ)⁻¹) * (Simple.Ms σ S' * (Simple.Ms σ S * Simple.ρ F * (Simple.Ms σ S)ᴴ) * (Simple.Ms σ S')ᴴ).trace) ∧
    ∀ s : ℕ, ∃ (θ : Fin m → Equiv.Perm (Fin (k + s + 1))) (start : Bits k → Page (k + s)), Fits σ θ (Fin.castAdd s) id ∧ (∀ h, atWays (Fin.castAdd s) (start h) = h) ∧ (∀ h, (start h).book = ∅) ∧
      ∀ (h : Bits k) (Ts : List (Measured (k + s) k m)), (∀ T ∈ Ts, ∃ i, T.spare = Fin.natAdd k i) → (Ts.map Measured.spare).Nodup → Ready (Fin.castAdd s) Ts (start h) := by
  refine ⟨fun f Ts P h => ?_, fun f Ts P h h0 e => the_whole_bill f Ts P h h0 e, fun f r r' b b' start hs h0 hr S S' F N N' => ?_, there_is_room σ⟩
  · obtain ⟨a, c, w, -⟩ := any_number_of_measurements f Ts P h; exact ⟨a, c, w⟩
  · rw [← two_in_turn_is_quantum_theorys S S' F N N']
    simp only [two_in_turn_from_whole_bills f r r' b b' start hs h0 hr]

/-! ## How often -/

/-- **How often.** `World` is the one fact, in full: each time one answer comes, its rate settles, and the rate goes by what the experiment leaves with each answer. Grant it.
(a) In every experiment each answer has its share for a rate. (b) For one question asked of a family, that is `tr (ρ A)`, where `A` is the matrix of the event that the answer is. (c) There is a way for answers to come in which all of it holds. (d) Without the last part, one answer could come every time -/
theorem theorem25 [Movers] :
    (∀ (w : World fun n => Movers.mv n) {n : ℕ} {T : Trial n} (a : Asked (fun n => Movers.mv n) T) (i : T.ι), RateOf (w.comes a) i (shareOf T i)) ∧
    (∀ (w : World fun n => Movers.mv n) (H : Fam n) (live : self H ≠ 0) {κ : Type} [Fintype κ] (γ : Fin n → κ) (S : Merged n) (c : ℕ) (hc : 1 ≤ c) (hS : KeepsTheTable (fun n => Movers.mv n) S c),
      ∃ E : κ → Merged n, (∀ k G, group γ k (Stages.after S G) = Stages.after (E k) G) ∧
        ∀ k, RateOf (fun j => (w.comes (.next (.start H live) (fun _ => κ) (fun _ => γ) (fun _ => S) c hc fun _ => hS) j).2) k (density [H] * asks (4 * c ^ 2) [E k]).trace.re) ∧
    Nonempty (World fun n => Movers.mv n) ∧
    ∃ comes : ∀ {n : ℕ} {T : Trial n}, Asked (fun n => Movers.mv n) T → ℕ → T.ι, (∀ {n : ℕ} {T : Trial n} (a : Asked (fun n => Movers.mv n) T) (i : T.ι), ∃ q, RateOf (comes a) i q) ∧
      ∀ {n : ℕ} {T : Trial n} (a : Asked (fun n => Movers.mv n) T), ∃ i, RateOf (comes a) i 1 :=
  ⟨fun w _ _ a i => w.every_trial_counted joined a i, fun w H live _ _ γ S c hc hS => w.as_quantum_theory_says joined H live γ S c hc hS, let ⟨w, _⟩ := there_is_a_world (fun n => Movers.mv n); ⟨w⟩, without_the_fact _⟩

/-! ## The example -/

/-- two rings, and the exchange of them -/
def swap : Fin 1 → Equiv.Perm (Fin 2) := fun _ => Equiv.swap 0 1
/-- done and exchanged. And the same with every ring turned twice after the exchange -/
def plus : List (List (Step 2 1)) := [[], [.inr 0]]
def minus : List (List (Step 2 1)) := [[], [.inr 0, .inl 0, .inl 0, .inl 1, .inl 1]]
def alikeTwo : Bits 2 := ![(true, true), (true, true)]
def halfApart : Bits 2 := ![(true, true), (false, false)]
def quarterApart : Bits 2 := ![(true, true), (false, true)]

/-- **the example.** Each reading has size 2. What `plus` leaves of the three has size 8, 0 and 4, and what `minus` leaves, 0, 8 and 4. And any one run alone leaves size 2 -/
theorem the_example : (∀ x ∈ [alikeTwo, halfApart, quarterApart], self [x] = 2 ∧ ∀ u ∈ plus ++ minus, self (done swap [u] [x]) = 2) ∧
    (self (done swap plus [alikeTwo]) = 8 ∧ self (done swap minus [alikeTwo]) = 0) ∧ (self (done swap plus [halfApart]) = 0 ∧ self (done swap minus [halfApart]) = 8) ∧
    self (done swap plus [quarterApart]) = 4 ∧ self (done swap minus [quarterApart]) = 4 := by decide +kernel

end MainPaper

#print axioms MainPaper.theorem12
#print axioms MainPaper.theorem13
#print axioms MainPaper.theorem15
#print axioms MainPaper.theorem17
#print axioms MainPaper.theorem18
#print axioms MainPaper.theorem19
#print axioms MainPaper.theorem20
#print axioms MainPaper.theorem22
#print axioms MainPaper.theorem25
#print axioms MainPaper.the_example
