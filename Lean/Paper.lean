/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MainMore
import MainBell
import MainTime
import MainDirections
import MainReference
import Outside
import Together
import JustTogether
import Realize

/-!
**The theorems of the article, as `Paper.theorem1` to `Paper.theorem48`.** The last table of its Technical Supplement says which is which.

Most are proved in the files above and are only named again here. Written out are 10, 11, 13, 18 and 24, which put together what the paper puts together.
The paper's words for the Lean's: a strip is a ring; a step is a turn; the system is the page; the ledger is the book; a configuration is a reading; a process is a run; a superposition is a family and its amplitude is `num`; a coherent sum is `Merged`; an overlap is a score;
an ensemble is a `State`, an operation an `Event`, a weight a share, a norm `self`; a subsystem is a member; an outcome is an answer; a pointer is a meter; a clock is a watch.
-/

set_option autoImplicit false

namespace Paper

open Minimal Minimal.Stages
open Simple (Bits turn Step steps step val)

alias theorem1 := MainPaper.theorem2
alias theorem2 := MainPaper.theorem1
alias theorem3 := MainPaper.theorem3
alias theorem4 := MainPaper.theorem4
alias theorem5 := MainPaper.theorem5
alias theorem6 := MainPaper.theorem6
alias theorem7 := MainPaper.theorem7
alias theorem8 := MainPaper.theorem8
alias theorem9 := MainPaper.theorem9

/-- **One count.** For any run, by any road: the lines that made a new record, the records in the second book and not in the first, the halvings of what is open; and the bill, in `ε` -/
theorem theorem10 {n m : ℕ} (σ : Fin m → Equiv.Perm (Fin (n + 1))) (w : List (Line n m)) (P : Page n) :
    (newOnes σ w P = ((Minimal.run σ w P).book \ P.book).card ∧ (Minimal.run σ w P).book.card = P.book.card + newOnes σ w P ∧ (leftOpen P.book).card = 2 ^ newOnes σ w P * (leftOpen (Minimal.run σ w P).book).card) ∧
    ∀ ε : ℝ, ε * (Minimal.run σ w P).book.card - ε * P.book.card = ε * newOnes σ w P := by
  refine ⟨the_counts_are_one σ w P, fun ε => ?_⟩
  rw [(the_counts_are_one σ w P).2.1]; push_cast; ring

/-- **The full ledger** -/
theorem theorem11 {n m : ℕ} (σ : Fin m → Equiv.Perm (Fin (n + 1))) (hn : 0 < n) :
    (∀ P : Page n, P.True → P.book = Finset.univ → (∀ a, P.reads a = (true, true)) ∧ (∀ ρ : Equiv.Perm (Fin n), (fun a => P.reads (ρ a)) = P.reads) ∧ (leftOpen P.book).card = 1 ∧ ∀ w : List (Line n m), Minimal.run σ w P = P) ∧
    (∀ P : Page n, P.True → ∃ w : List (Line n m), (Minimal.run σ w P).book = Finset.univ) ∧
    ∀ (P : Page n) (y : Bits n), (∀ o ∈ P.book, side o.2 (y o.1) = P.shows o) ↔ ∃ l : List (Fin n), (Minimal.run σ (l.map fun a => .hold (.inl a.succ)) P).reads = y ∧ (Minimal.run σ (l.map fun a => .hold (.inl a.succ)) P).book = P.book :=
  ⟨fun P t f => the_full_end σ hn P t f, from_anywhere_to_full σ, what_is_open_can_be_reached σ⟩

alias theorem12 := MainPaper.theorem11

/-- **A comparison.** (a) With a swap for each two strips, any process can be done with the reference left alone. (b), (c) and the rest are said of the bill of a trial in `MainForm` -/
theorem theorem13 {n : ℕ} :
    (∀ u : List (Step n (n * n)), ∃ w : List (Step (n + 1) ((n + 1) * (n + 1))), (∀ s ∈ w, ¬ Moves (everyExchange (n + 1)) s 0) ∧ ∀ x : Bits (n + 1), steps (everyExchange (n + 1)) w x 0 = x 0 ∧
      (fun a : Fin n => told (steps (everyExchange (n + 1)) w x 0) (steps (everyExchange (n + 1)) w x a.succ)) = steps (everyExchange n) u fun a => told (x 0) (x a.succ)) ∧
    (letI := aMoverForEachTwo
     ((∀ x : Reading n, ∃ P : Page n, P.book = ∅ ∧ P.reads = x) ∧
        ∀ (u : Stages.Run n) (P : Page n), P.book = ∅ → (left ((linesFor u).map .hold) P).reads = Stages.run u P.reads ∧ (left ((linesFor u).map .hold) P).book = ∅) ∧
      (∀ (e : Reading n) (u : Stages.Run n) (P : Page n), P.book = ∅ → Goes (trial (u ++ test e)) P ∧ ((left (trial (u ++ test e)) P).book.card : ℤ) = n + score e u P.reads) ∧
      ∀ (e : Reading n) (u : Stages.Run n) (x : Reading n), -(n : ℤ) ≤ score e u x ∧ score e u x ≤ n ∧ (score e u x = n ↔ Stages.run u x = e)) :=
  ⟨MainPaper.the_reference_alone, letI := aMoverForEachTwo; MainPaper.theorem12⟩

alias theorem14 := MainPaper.theorem13
alias theorem15 := MainPaper.theorem14
alias theorem16 := MainPaper.theorem15
alias theorem17 := MainPaper.theorem16

/-- the net of a list, output by output, is the amplitude: the first outputs have its real parts, and the second its imaginary parts -/
theorem net_is_the_amplitude {n : ℕ} (F : Fam n) (a : Fin n) : Forcing.net (F.map Forcing.marks) (a, false) = (Stages.num F a).re ∧ Forcing.net (F.map Forcing.marks) (a, true) = (Stages.num F a).im := by
  induction F with
  | nil => simp [Forcing.net, Stages.num]
  | cons x F ih =>
    have one : Forcing.sg (Forcing.marks x (a, false)) = (val (x a)).re ∧ Forcing.sg (Forcing.marks x (a, true)) = (val (x a)).im := by
      rcases h : x a with ⟨p, q⟩; cases p <;> cases q <;> simp [Forcing.marks, Forcing.sg, h, val]
    have c : Stages.num (x :: F) a = val (x a) + Stages.num F a := by simp [Stages.num, vec]
    rw [c, Complex.add_re, Complex.add_im, ← ih.1, ← ih.2, ← one.1, ← one.2]
    simp [Forcing.net]

/-- **What a bill can tell** -/
theorem theorem18 {n : ℕ} {V : Finset (Fin n × Bool) → ℝ} {ε : ℝ} (hε : 0 < ε) (h : ∀ K, V K = ε * K.card) :
    (∀ F G : Fam n, Forcing.ToldAlike V (F.map Forcing.marks) (G.map Forcing.marks) ↔ Stages.num F = Stages.num G) ∧
    (∀ H F : List (Fin n × Bool → Bool), Forcing.ToldAlike V (H.flatMap (fun x => [x, Forcing.over x]) ++ F) F) ∧
    ∀ q : List (Fin n × Bool → Bool) → ℝ, (∀ F G, Forcing.ToldAlike V F G → q F = q G) → (∀ F, 0 ≤ q F) → (∀ F G, q (F ++ G) = q F + q G) → ∀ F, q F = 0 := by
  refine ⟨fun F G => (Forcing.what_a_lot_tells hε h _ _).trans ⟨fun e => funext fun a => ?_, fun e p => ?_⟩, Forcing.two_that_cancel h, Forcing.ways_cant_be_counted_apart h⟩
  · exact Complex.ext (by rw [← (net_is_the_amplitude F a).1, ← (net_is_the_amplitude G a).1, e]) (by rw [← (net_is_the_amplitude F a).2, ← (net_is_the_amplitude G a).2, e])
  · obtain ⟨a, b⟩ := p; cases b
    · rw [(net_is_the_amplitude F a).1, (net_is_the_amplitude G a).1, e]
    · rw [(net_is_the_amplitude F a).2, (net_is_the_amplitude G a).2, e]

alias theorem19 := MainPaper.theorem17
alias theorem20 := MainPaper.theorem18
alias theorem21 := MainPaper.theorem19
alias theorem22 := MainPaper.theorem20
alias theorem23 := Forcing.the_model_is_forced

/-- **None can be left out.** The machine meets the four conditions, and none of them follows from the other three -/
theorem theorem24 [Movers] :
    (∀ n, Forcing.NothingLost (Forcing.model n) ∧ Forcing.AllReached (Forcing.model n) ∧ Forcing.OneMeasure (Forcing.model n) ∧ (0 < n → ∃ w, Forcing.CommonStep (Forcing.model n) w)) ∧
    (¬ Forcing.NothingLost Forcing.looksFirst ∧ Forcing.AllReached Forcing.looksFirst ∧ Forcing.OneMeasure Forcing.looksFirst ∧ ∃ w, Forcing.CommonStep Forcing.looksFirst w) ∧
    (Forcing.NothingLost Forcing.notAllReached ∧ ¬ Forcing.AllReached Forcing.notAllReached ∧ Forcing.OneMeasure Forcing.notAllReached ∧ ∃ w, Forcing.CommonStep Forcing.notAllReached w) ∧
    (Forcing.NothingLost Forcing.sideBySide ∧ Forcing.AllReached Forcing.sideBySide ∧ ¬ Forcing.OneMeasure Forcing.sideBySide ∧ ∃ w, Forcing.CommonStep Forcing.sideBySide w) ∧
    ∀ k, Forcing.NothingLost (Forcing.bare (2 * k + 1)) ∧ Forcing.AllReached (Forcing.bare (2 * k + 1)) ∧ Forcing.OneMeasure (Forcing.bare (2 * k + 1)) ∧ ¬ ∃ w, Forcing.CommonStep (Forcing.bare (2 * k + 1)) w :=
  ⟨fun n => ⟨(Forcing.the_model_meets_them n).1, (Forcing.the_model_meets_them n).2.1, (Forcing.the_model_meets_them n).2.2.1, fun h => Forcing.the_model_has_a_common_step h⟩, Forcing.none_can_be_left_out⟩

alias theorem25 := Forcing.the_occupants_price
alias theorem26 := MainPaper.theorem21
alias theorem27 := MainPaper.theorem26
alias theorem28 := MainPaper.theorem22
alias theorem29 := MainPaper.theorem23
alias theorem30 := MainPaper.theorem24
alias theorem31 := MainPaper.theorem25
alias theorem32 := MainPaper.theorem28
alias theorem33 := MainPaper.theorem29
alias theorem34 := MainPaper.theorem30
alias theorem35 := MainPaper.theorem31
alias theorem36 := MainPaper.theorem32
alias theorem37 := MainPaper.theorem33
alias theorem38 := MainPaper.theorem27
alias theorem39 := MainPaper.theorem34
alias theorem40 := MainPaper.theorem35
alias theorem41 := MainPaper.theorem36
alias theorem42 := MainPaper.theorem37

/-- the marks of a reading with every strip one step on are the marks one step on -/
theorem onward_marks {n : ℕ} (x : Reading n) : Forcing.onward (Forcing.marks x) = Forcing.marks fun a => turn (x a) := by
  funext ⟨a, b⟩; cases b <;> simp [Forcing.onward, Forcing.marks, turn]

/-- **Addition.** One comparison `e` with all the members of a list in common, at one price for each record.
(a) Half the difference between it and the comparison with `e` reversed is, in `ε`, the sum of the overlaps of the members, and that is half the real part of the inner product of `e` with the amplitude of the list; and it adds.
(b) Were each member compared with something of its own, everything would be told, member by member.
(c) One member at a time, each in its turn, tells by its bills added up what the whole list tells -/
theorem theorem43 {n : ℕ} {V : Finset (Fin n × Bool) → ℝ} {ε : ℝ} (hε : 0 < ε) (h : ∀ K, V K = ε * K.card) :
    (∀ (F : Fam n) (e : Reading n),
      (Forcing.lotBill V (F.map Forcing.marks) (Forcing.marks e) - Forcing.lotBill V (F.map Forcing.marks) (Forcing.over (Forcing.marks e))) / 2 = ε * (F.map fun x => (Forcing.same (Forcing.marks x) (Forcing.marks e) : ℝ) - n).sum ∧
      (Forcing.lotBill V (F.map Forcing.marks) (Forcing.marks e) - Forcing.lotBill V (F.map Forcing.marks) (Forcing.over (Forcing.marks e))) / 2 = ε * (1 / 2 * (∑ a, star (val (e a)) * Stages.num F a).re)) ∧
    (∀ (k : ℕ) (F G : Fin k → Fin n × Bool → Bool), (∀ e e' : Fin k → Fin n × Bool → Bool, ∑ i, V (Forcing.kept (F i) (e i)) - ∑ i, V (Forcing.kept (F i) (e' i)) = ∑ i, V (Forcing.kept (G i) (e i)) - ∑ i, V (Forcing.kept (G i) (e' i))) ↔ F = G) ∧
    ∀ (F : List (Fin n × Bool → Bool)) (e e' : Fin n × Bool → Bool), (F.map fun x => Forcing.lotBill V [x] e - Forcing.lotBill V [x] e').sum = Forcing.lotBill V F e - Forcing.lotBill V F e' := by
  refine ⟨fun F e => ⟨?_, ?_⟩, fun k F G => Forcing.asked_one_by_one hε h F G, fun F e e' => Forcing.a_toss_adds_too F e e'⟩
  · induction F with
    | nil => simp [Forcing.lotBill]
    | cons x F ih =>
      have a := (Forcing.the_score h [Forcing.marks x] (F.map Forcing.marks) (Forcing.marks e)).2.1
      have b := (Forcing.the_score h [Forcing.marks x] (F.map Forcing.marks) (Forcing.marks e)).2.2 (Forcing.marks x)
      simp only [List.map_cons, List.sum_cons, mul_add, ← ih]
      rw [List.singleton_append] at a
      rw [a, b]; simp
  · rw [(Forcing.the_score h (F.map Forcing.marks) [] (Forcing.marks e)).1, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, (net_is_the_amplitude F _).1, (net_is_the_amplitude F _).2, Complex.re_sum]
    have : ∀ a, (star (val (e a)) * Stages.num F a).re = (Stages.num F a).im * Forcing.sg (Forcing.marks e (a, true)) + (Stages.num F a).re * Forcing.sg (Forcing.marks e (a, false)) := fun a => by
      rcases c : e a with ⟨p, q⟩; cases p <;> cases q <;> simp [Forcing.marks, Forcing.sg, c, val] <;> ring
    simp only [this]; ring

/-- **The closed interferometer.** Leave the strips alone, or exchange them in pairs and step each once; then leave them alone, or exchange them and step each three times. The four runs together tell what the first configuration tells twice -/
theorem theorem44 {n : ℕ} {V : Finset (Fin n × Bool) → ℝ} {ε : ℝ} (h : ∀ K, V K = ε * K.card) (σ : Fin n → Fin n) (s : ∀ a, σ (σ a) = a) (x : Reading n) :
    let u : Reading n → Reading n := fun y a => turn (y (σ a))
    let v : Reading n → Reading n := fun y a => turn (turn (turn (y (σ a))))
    Forcing.ToldAlike V ([x, u x, v x, v (u x)].map Forcing.marks) ([x, x].map Forcing.marks) := by
  intro u v
  have ex : ∀ y : Reading n, Forcing.exch σ (Forcing.marks y) = Forcing.marks fun a => y (σ a) := fun y => by
    funext ⟨a, b⟩; cases b <;> simp [Forcing.exch, Forcing.marks]
  have hu : ∀ y, Forcing.marks (u y) = Forcing.out σ (Forcing.marks y) := fun y => by rw [Forcing.out, ex, onward_marks]
  have hv : ∀ y, Forcing.marks (v y) = Forcing.back σ (Forcing.marks y) := fun y => by rw [Forcing.back, ex, onward_marks, onward_marks, onward_marks]
  simp only [List.map_cons, List.map_nil, hv, hu]
  exact Forcing.together_it_comes_home h σ s (Forcing.marks x)

open scoped Matrix

/-- **Superposition.** Some processes, and no record of which. An account gives each set of them the chance `p` that just those are present; and those that are present add.
(S1) `p` goes by how many are in the set. (S2) Something, of any number of parts, brings every configuration home up to a factor, whichever were present, and something does come home.
(a) Then all of them are present, always, unless they are all one process up to a factor. (b) Wherever the operator of all of them together is a multiple of a unitary one, that account meets both. (c) If one process is present each time, it is enough that configurations that differ never come to be the same -/
theorem theorem45 [Movers] {n : ℕ} {K : Type} [Fintype K] [DecidableEq K] (w : K → Minimal.Stages.Run n) :
    (∀ (J : Type) (p : Finset K → ℝ) (N : J → Matrix (Fin n) (Fin n) ℂ), (∀ C, 0 ≤ p C) → ∑ C, p C = 1 → (∀ C D : Finset K, C.card = D.card → p C = p D) →
      (∀ C, 0 < p C → (∀ j, ∀ x : Reading n, ∃ c : ℂ, (N j * ∑ k ∈ C, mat1 (w k)) *ᵥ vec x = c • vec x) ∧ ∃ j, N j * ∑ k ∈ C, mat1 (w k) ≠ 0) →
      (p Finset.univ = 1 ∧ ∀ C, C ≠ Finset.univ → p C = 0) ∨ ∀ k l, ∃ c : ℂ, mat1 (w k) = c • mat1 (w l)) ∧
    (∀ c : ℂ, c ≠ 0 → 0 < n → (∑ k, mat1 (w k))ᴴ * ∑ k, mat1 (w k) = c • 1 →
      ∀ C : Finset K, 0 < (if C = Finset.univ then (1 : ℝ) else 0) → (∀ x : Reading n, ((∑ k, mat1 (w k))ᴴ * ∑ k ∈ C, mat1 (w k)) *ᵥ vec x = c • vec x) ∧ (∑ k, mat1 (w k))ᴴ * ∑ k ∈ C, mat1 (w k) ≠ 0) ∧
    ∀ q : K → ℝ, (∀ k l x y, 0 < q k → 0 < q l → Stages.run (w k) x = Stages.run (w l) y → x = y) → ∀ k l, 0 < q k → 0 < q l → Stages.run (w k) = Stages.run (w l) := by
  have unit : ∀ k, IsUnit (mat1 (w k)) := fun k => IsUnit.of_mul_eq_one_right _ (mat1_unitary (w k))
  refine ⟨fun J p N pos one s b => ?_, fun c c0 hn h C hC => ?_, fun q h => Undo.nothing_held_erased_no_choice (fun k => Stages.run (w k)) q h⟩
  · by_cases all : ∀ k l, ∃ c : ℂ, mat1 (w k) = c • mat1 (w l)
    · exact .inr all
    · push Not at all
      exact .inl (Undo.just_together (U := fun k => mat1 (w k)) (N := N) pos one s b unit all)
  · have : C = Finset.univ := by by_contra n; rw [if_neg n] at hC; exact lt_irrefl _ hC
    subst this
    refine ⟨fun x => by rw [h, Matrix.smul_mulVec, Matrix.one_mulVec], fun z => c0 ?_⟩
    rw [h] at z; have := congrFun (congrFun z ⟨0, hn⟩) ⟨0, hn⟩; simpa using this

/-- **Recorded outcomes.** (a) With every way to put signs to its `k` processes, any coherent sum is one of the branches of an operation that is complete. (b) Every superposition is a coherent sum applied to one configuration. (c) Every complete operation comes of one coherent sum whose operator is a multiple of a unitary one, on more strips, and a look at which strips -/
theorem theorem46 [Movers] {n : ℕ} :
    (∀ S : Merged n, S ∈ signs S ∧ inAll (signs S) = ((2 ^ S.length * S.length : ℕ) : ℂ) • 1) ∧
    (∀ (x : Reading n) (P : Fam n), ∃ S : Merged n, Stages.after S [x] = P) ∧
    ∀ (E : Event n) (N : ℕ), inAll E = (N : ℂ) • 1 →
      ∃ (m : ℕ) (e : Fin n ⊕ ((Fin E.length × Fin N) × Fin n) ≃ Fin m) (V : Merged m), m = n * (1 + E.length * N) ∧ (mat V)ᴴ * mat V = ((2 * N ^ 2) ^ 2 : ℂ) • 1 ∧
        ∀ (P : Fam m) (ψ : Fin n → ℂ), (fun s => Stages.num P (e s)) = Sum.elim ψ (0 : (Fin E.length × Fin N) × Fin n → ℂ) →
          (fun s => Stages.num (Stages.after V P) (e s)) = Sum.elim (0 : Fin n → ℂ) (fun p : (Fin E.length × Fin N) × Fin n => 2 * N * (mat (E.get p.1.1) *ᵥ ψ) p.2) :=
  ⟨fun S => ⟨itself S, nothing_left_out S⟩, from_one_reading, any_event_from_one_that_goes_back⟩

/-- **Absolute totals.** Let the whole of a bill be available and not only how it changes. Then two lists are alike, against everything, exactly when they have the same amplitude and are equally long -/
theorem theorem47 {n : ℕ} (hn : 0 < n) {V : Finset (Fin n × Bool) → ℝ} {ε : ℝ} (hε : 0 < ε) (h : ∀ K, V K = ε * K.card) (F G : Fam n) :
    (∀ e, Forcing.lotBill V (F.map Forcing.marks) e = Forcing.lotBill V (G.map Forcing.marks) e) ↔ Stages.num F = Stages.num G ∧ F.length = G.length := by
  constructor
  · intro t
    refine ⟨((theorem18 hε h).1 F G).1 fun e e' => by rw [t e, t e'], ?_⟩
    have a := Forcing.the_whole_bill_tells_how_many h (F.map Forcing.marks) fun _ => true
    have b := Forcing.the_whole_bill_tells_how_many h (G.map Forcing.marks) fun _ => true
    rw [t, t, b] at a
    have c : (0 : ℝ) < Fintype.card (Fin n × Bool) := by simp; omega
    simp only [List.length_map] at a
    have := mul_right_cancel₀ c.ne' a
    exact_mod_cast (mul_left_cancel₀ hε.ne' this).symm
  · rintro ⟨a, l⟩ e
    have d := ((theorem18 hε h).1 F G).2 a e (Forcing.over e)
    have x := Forcing.the_whole_bill_tells_how_many h (F.map Forcing.marks) e
    have y := Forcing.the_whole_bill_tells_how_many h (G.map Forcing.marks) e
    simp only [List.length_map, l] at x y
    linarith

/-- **Directions with no part in the motion.** (a) However many directions there are, three at most are told by the rings. (b) Put a motion into a wider space, with every hop where it was. It is a motion there too,
and it goes in the wider space as it went in the narrow one. (c) In any direction that all its hops leave alone, the rings have no say. So nothing but the demand that they have a say in every direction keeps such directions out -/
theorem theorem48 {V W : Type*} [AddCommGroup V] [DecidableEq V] [Module ℝ V] [AddCommGroup W] [DecidableEq W] [Module ℝ W]
    {S : Finset V} {A : V → Matrix (Fin 2) (Fin 2) ℂ} (k : Goes.Alike S A) (j : V →ₗ[ℝ] W) (hj : Function.Injective j) :
    Module.finrank ℝ (LinearMap.range (Goes.arrow S A)) ≤ 3 ∧
    Goes.Alike (S.map ⟨j, hj⟩) (fun w => ∑ h ∈ S, if j h = w then A h else 0) ∧
    (∀ p : W →ₗ[ℝ] ℝ, Goes.arrow (S.map ⟨j, hj⟩) (fun w => ∑ h ∈ S, if j h = w then A h else 0) p = Goes.arrow S A (p.comp j)) ∧
    ∀ p : W →ₗ[ℝ] ℝ, (∀ h ∈ S, p (j h) = 0) → Goes.arrow (S.map ⟨j, hj⟩) (fun w => ∑ h ∈ S, if j h = w then A h else 0) p = 0 := by
  have val : ∀ h ∈ S, (∑ x ∈ S, if j x = j h then A x else 0) = A h := fun h m => by
    rw [Finset.sum_eq_single h (fun b _ n => if_neg fun e => n (hj e)) (fun n => (n m).elim), if_pos rfl]
  have go : ∀ p : W →ₗ[ℝ] ℝ, Goes.going (S.map ⟨j, hj⟩) (fun w => ∑ h ∈ S, if j h = w then A h else 0) p = Goes.going S A (p.comp j) := fun p => by
    simp only [Goes.going, Goes.flat, Finset.sum_map, Function.Embedding.coeFn_mk, LinearMap.comp_apply]
    have a : ∑ h ∈ S, (∑ x ∈ S, if j x = j h then A x else 0) = ∑ h ∈ S, A h := Finset.sum_congr rfl val
    have b : ∑ h ∈ S, ((p (j h) : ℝ) : ℂ) • (∑ x ∈ S, if j x = j h then A x else 0) = ∑ h ∈ S, ((p (j h) : ℝ) : ℂ) • A h := Finset.sum_congr rfl fun h m => by rw [val h m]
    rw [a, b]
  have ar : ∀ p : W →ₗ[ℝ] ℝ, Goes.arrow (S.map ⟨j, hj⟩) (fun w => ∑ h ∈ S, if j h = w then A h else 0) p = Goes.arrow S A (p.comp j) := fun p => by
    show Three.three _ = Three.three _; rw [go]
  refine ⟨?_, ?_, ar, fun p z => ?_⟩
  · simpa using (LinearMap.range (Goes.arrow S A)).finrank_le
  · have all : ∀ d : V, (∑ x ∈ S, if j x = j d then A x else 0) = A d := fun d => by
      by_cases m : d ∈ S
      · exact val d m
      · rw [k.ways d m]; exact Finset.sum_eq_zero fun x mx => if_neg fun e => m (by rw [← hj e]; exact mx)
    refine ⟨fun w n => Finset.sum_eq_zero fun h m => if_neg fun e => n (Finset.mem_map.2 ⟨h, m, e⟩), fun x x' a b => ?_⟩
    simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
    by_cases r : ∃ d, j d = x - x'
    · obtain ⟨d, e⟩ := r
      have c : ∀ h ∈ S, star ((∑ y ∈ S, if j y = j h then A y else 0) *ᵥ a) ⬝ᵥ ((∑ y ∈ S, if j y = x + j h - x' then A y else 0) *ᵥ b) = star (A h *ᵥ a) ⬝ᵥ (A (d + h - 0) *ᵥ b) := fun h _ => by
        have f : x + j h - x' = j (d + h - 0) := by rw [sub_zero, map_add, e]; abel
        rw [f, all, all]
      rw [Finset.sum_congr rfl c, k.keeps d 0 a b]
      have g : d = 0 ↔ x = x' := by rw [← sub_eq_zero (a := x), ← e, map_eq_zero_iff j hj]
      by_cases z : x = x' <;> simp [g, z]
    · have ne : x ≠ x' := fun e => r ⟨0, by rw [e, sub_self, map_zero]⟩
      rw [if_neg ne]
      refine Finset.sum_eq_zero fun h _ => ?_
      have f : (∑ y ∈ S, if j y = x + j h - x' then A y else 0) = 0 := Finset.sum_eq_zero fun y _ => if_neg fun e => r ⟨y - h, by rw [map_sub, e]; abel⟩
      rw [f, Matrix.zero_mulVec, dotProduct_zero]
  · rw [ar]; show Three.three _ = _
    have : Goes.going S A (p.comp j) = 0 := by
      rw [Goes.going, Finset.sum_eq_zero fun h m => by rw [LinearMap.comp_apply, z h m]; simp, Matrix.mul_zero]
    rw [this]; ext i; fin_cases i <;> simp [Three.three]

end Paper
#print axioms Paper.theorem1
#print axioms Paper.theorem2
#print axioms Paper.theorem3
#print axioms Paper.theorem4
#print axioms Paper.theorem5
#print axioms Paper.theorem6
#print axioms Paper.theorem7
#print axioms Paper.theorem8
#print axioms Paper.theorem9
#print axioms Paper.theorem10
#print axioms Paper.theorem11
#print axioms Paper.theorem12
#print axioms Paper.theorem13
#print axioms Paper.theorem14
#print axioms Paper.theorem15
#print axioms Paper.theorem16
#print axioms Paper.theorem17
#print axioms Paper.theorem18
#print axioms Paper.theorem19
#print axioms Paper.theorem20
#print axioms Paper.theorem21
#print axioms Paper.theorem22
#print axioms Paper.theorem23
#print axioms Paper.theorem24
#print axioms Paper.theorem25
#print axioms Paper.theorem26
#print axioms Paper.theorem27
#print axioms Paper.theorem28
#print axioms Paper.theorem29
#print axioms Paper.theorem30
#print axioms Paper.theorem31
#print axioms Paper.theorem32
#print axioms Paper.theorem33
#print axioms Paper.theorem34
#print axioms Paper.theorem35
#print axioms Paper.theorem36
#print axioms Paper.theorem37
#print axioms Paper.theorem38
#print axioms Paper.theorem39
#print axioms Paper.theorem40
#print axioms Paper.theorem41
#print axioms Paper.theorem42
#print axioms Paper.theorem43
#print axioms Paper.theorem44
#print axioms Paper.theorem45
#print axioms Paper.theorem46
#print axioms Paper.theorem47
#print axioms Paper.theorem48
