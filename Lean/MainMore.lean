/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MainBell
import WhyTwo
import InPairs
import EitherWay
import WhyPairs
import OneBook
import AllTheOrders
import OnePage
import MinimalThree

/-!
**Six more statements on the page,** `theorem14`, `16`, `21`, `23`, `24` and `27`. (The numbers are those of the names `MainPaper.theoremN`, and not those of the article.) Each has its own proof, in the files imported here, and in `MinimalMeter.lean` for 23. The last uses the watch of `MinimalWatch.lean`.
-/

set_option autoImplicit false

open Matrix Complex
open scoped ComplexOrder Kronecker

namespace MainPaper

open Minimal Minimal.Stages
open Simple (Bits turn Step steps self done val)

variable {n : ℕ}

/-- **Why a quarter turn.** A place is some outputs, each marked or not. The place after `d` steps has the number `c ^ d * v`, and the outputs that two places have alike are a constant and the real part of the product of their numbers (`Single`). (a) If some place is the first with every output turned over, `c` is `-1`, `i` or `-i`.
(b) If it is `i` or `-i`, the outputs go in pairs, and at each step every pair does the turn of a ring of two memories. (c) A loop of `k + 1` memories with one twist, begun with every output marked, comes home after `2 (k + 1)` steps and not before. It has such numbers with two memories, and then a step is `i` or `-i`, or else it has one memory and a step is `-1`.
(d) Begun anywhere, a loop with such numbers and a step of `i` or `-i` has twice an odd number of memories. Six will do, begun from 1, 1, 0, 0, 1, 1. (a), the count in (d) and the six are in `OneNumber` -/
theorem theorem14 :
    (∀ {ι : Type} [Fintype ι] [Nonempty ι] (P : ℕ → ι → Bool) (z : ℝ) (v c : ℂ), OneNumber.Single P z v c → ∀ e, (∀ i, P e i = !P 0 i) → (c = -1 ∨ c = I ∨ c = -I) ∧
      (c = I ∨ c = -I → ∃ (κ : Type) (_ : Fintype κ) (e : κ × Bool ≃ ι), ∀ d k, (P (d + 1) (e (k, false)), P (d + 1) (e (k, true))) = turn (P d (e (k, false)), P d (e (k, true))))) ∧
    ((∀ k, WhyTwo.place k (2 * (k + 1)) = WhyTwo.place k 0 ∧ ∀ d, 0 < d → d < 2 * (k + 1) → WhyTwo.place k d ≠ WhyTwo.place k 0) ∧
      (∀ (k : ℕ) (z : ℝ) (v c : ℂ), (∀ d e, (WhyTwo.same (WhyTwo.place k d) (WhyTwo.place k e) : ℝ) = z + (star (c ^ d * v) * (c ^ e * v)).re) → (k = 0 ∧ c = -1) ∨ (k = 1 ∧ (c = I ∨ c = -I))) ∧
      ∃ (z : ℝ) (v : ℂ), ∀ d e, (WhyTwo.same (WhyTwo.place 1 d) (WhyTwo.place 1 e) : ℝ) = z + (star (I ^ d * v) * (I ^ e * v)).re) ∧
    (∀ (k : ℕ) (x : Fin (k + 1) → Bool) (z : ℝ) (v c : ℂ), OneNumber.Single (fun d => OneNumber.pass^[d] x) z v c → (c = I ∨ c = -I) → ∃ m, k + 1 = 2 * (2 * m + 1)) ∧
    OneNumber.Single (fun d => OneNumber.pass^[d] (![true, true, false, false, true, true] : Fin 6 → Bool)) 3 (Real.sqrt 3 : ℂ) I :=
  ⟨fun _ _ _ _ h _ over => ⟨OneNumber.a_quarter_or_a_half h over, OneNumber.the_pairs h over⟩, ⟨fun _ => WhyTwo.twice_round, fun _ => WhyTwo.one_number, WhyTwo.two_will_do⟩,
    fun _ x _ _ _ h q => ((OneNumber.any_loop x h).2 q).2, OneNumber.six_will_do⟩

/-- **One bill.** The score of a family `E` after merged runs `S` on a family `P` is the score of one trial, on one page with a copy of the rings for each trial that was added up. Its bill, in one book, is the number of rings and that score -/
theorem theorem16 [Movers] (E : Fam n) (S : Merged n) (P : Fam n) : ∃ (M : ℕ) (ring : (Fin E.length × Fin S.length × Fin P.length) × Fin n ≃ Fin M) (W : Stages.Run M) (X Y : Reading M) (w : List (Line M (Movers.many (M + 1)))),
    M = E.length * (S.length * P.length) * n ∧ (∀ c, copy ring c X = P[c.2.2] ∧ copy ring c Y = E[c.1]) ∧ (∀ Z c, copy ring c (Stages.run W Z) = Stages.run S[c.2.1] (copy ring c Z)) ∧ score Y W X = scores E S P ∧
    ∀ page : Page M, page.book = ∅ → page.reads = X → ((Minimal.run (Movers.mv (M + 1)) w page).book.card : ℤ) = M + scores E S P := one_bill E S P

/-- **Why pairs.** Two members are held on one page of `N` rings (`Held`): each run of a member is some run of the page, one after another goes to one after another, merged runs that are scored alike by themselves are scored alike there, and to turn
every ring of the member once is to turn the page once. Let the runs of the one and of the other go in either order. (a) Then `N = m n k` for a whole number `k`, and for that the last of these isn't needed (`Loose`, in `EitherWay`). In one unitary change of basis the runs of each act on its own part of a pair and on nothing else.
(b) If a member's turns move no ring of the page, each ring of the page belongs to one pair, there are `k` rings to each pair, and a turn of a member's ring turns the rings of its pairs, once each, and no others. (c) They are so held on a page with one ring for each pair -/
theorem theorem21 [Movers] {m N : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (∀ (A : Loose m N) (B : Loose n N), InEitherOrder A B → ∃ k, N = m * n * k) ∧
    (∀ (A : Held m N) (B : Held n N), EitherOrder A B → ∃ (k : ℕ) (W : Matrix (Fin N) (Fin m × Fin n × Fin k) ℂ), N = m * n * k ∧ Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      (∀ u : Stages.Run m, mat1 (A.go u) = W * (mat1 u ⊗ₖ (1 : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ)) * Wᴴ) ∧
      ∀ v : Stages.Run n, mat1 (B.go v) = W * ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (mat1 v ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))) * Wᴴ) ∧
    (∀ (A : Held m N) (B : Held n N), EitherOrder A B → TurnsMoveNothing A → TurnsMoveNothing B → ∃ (k : ℕ) (at' : Fin N → Fin m × Fin n), N = m * n * k ∧ (∀ p, (Finset.univ.filter fun r => at' r = p).card = k) ∧
      (∀ i x r, Stages.run (A.go [.inl i]) x r = if (at' r).1 = i then turn (x r) else x r) ∧ ∀ j x r, Stages.run (B.go [.inl j]) x r = if (at' r).2 = j then turn (x r) else x r) ∧
    ∃ (A : Held m (m * n)) (B : Held n (m * n)), EitherOrder A B ∧ (∀ u, AtFirst n u (A.go u)) ∧ ∀ v, AtSecond m v (B.go v) :=
  ⟨fun A B free => a_ring_for_each_pair A B free hm hn, fun A B free => pairs_are_forced A B free hm hn, fun A B free hA hB => the_rings_are_pairs A B free hA hB hm hn, there_they_are m n⟩

/-- **One meter.** A meter is ready, and some answers try, one after another. (a) The first to try has it. One record is made, it is that answer's, and nothing undoes it. (b) So just one answer comes, if any tries. (c) The same tries in another order can give another answer.
(d) Let the slots stand alike. Then there is no rule that names the answer from the page before, and goes along when the answers are renamed -/
theorem theorem23 {n m : ℕ} {σ : Fin m → Equiv.Perm (Fin (n + 1))} {ι : Type} [DecidableEq ι] (μ : Meter σ ι) (P : Page n) (h : μ.Ready P) :
    (∀ (a : ι) (l : List ι), (Minimal.run σ (μ.tries (a :: l)) P).book = insert (μ.slot a, false) P.book ∧ ∀ w, Minimal.run σ w (Minimal.run σ (μ.tries (a :: l)) P) ≠ P) ∧
    (∀ l : List ι, l ≠ [] → ∃! a, (μ.slot a, false) ∈ (Minimal.run σ (μ.tries l) P).book) ∧
    (∀ (l : List ι) (a : ι), a ∈ l → ∃ l', l'.Perm l ∧ (μ.slot a, false) ∈ (Minimal.run σ (μ.tries l') P).book) ∧
    ((∃ a b : ι, a ≠ b) → (∀ a b, P.ring (μ.slot a).succ = P.ring (μ.slot b).succ) → ∀ pick : Page n → ι, ¬ ∀ (π : Equiv.Perm ι) (Q : Page n), pick (μ.rename π Q) = π.symm (pick Q)) :=
  ⟨fun a l => ⟨(μ.the_first_has_it a l P h).1, fun w q => μ.it_can_not_be_undone (a :: l) (List.cons_ne_nil _ _) P h ⟨w, q⟩⟩, fun l hl => μ.just_one_answer l hl P h, fun l a ha => μ.whoever_tries_can_have_it l a ha P h,
    fun two alike pick => μ.no_rule_says_which two P alike pick⟩

open Classical in
/-- **How often, by counting orders.** What an experiment leaves with an answer has twice its size in places: the outputs alike less those unlike, over all pairs of its readings. Each place tries for its answer, one after another in some order, at one meter.
(a) An answer that has a place, and only such a one, can come. (b) Of all the orders of the places, the part in which answer `i` comes is its share. (c) Do the experiment `N` times. Of all the ways in which the `N` orders can come, the part in which the rate of `i` is off its share by `δ` or more is at most one in `4 N δ²` -/
theorem theorem24 [Movers] {T : Trial n} (a : Asked (fun n => Movers.mv n) T) (o : Order T) (i : T.ι) :
    ((((T.left i).map fun e => ((T.left i).map fun x => (Minimal.alike e x : ℤ) - Minimal.unlike e x).sum).sum) = 2 * self (T.left i)) ∧
    (self (T.left i) = 0 → ∀ o : Order T, firstOf (fun n => Movers.mv n) a o ≠ i) ∧
    (((Finset.univ.filter fun π : Equiv.Perm (Fin (Fintype.card T.Place)) => firstOf (fun n => Movers.mv n) a (π.trans o) = i).card : ℝ) / Fintype.card (Equiv.Perm (Fin (Fintype.card T.Place))) = shareOf T i) ∧
    ∀ (N : ℕ) (_ : 1 ≤ N) (δ : ℝ) (_ : 0 < δ), ((Finset.univ.filter fun s : Fin N → Equiv.Perm (Fin (Fintype.card T.Place)) =>
      δ ≤ |((Finset.univ.filter fun j => firstOf (fun n => Movers.mv n) a ((s j).trans o) = i).card : ℝ) / N - shareOf T i|).card : ℝ) / Fintype.card (Fin N → Equiv.Perm (Fin (Fintype.card T.Place))) ≤ 1 / (4 * N * δ ^ 2) :=
  ⟨by simp only [Minimal.alike_and_unlike, self, List.sum_map_mul_left], fun z o => what_leaves_nothing_never_comes _ a i z o, out_of_all_the_orders _ a o i, fun N hN δ hδ => nearly_all_orders _ a o i N hN δ hδ⟩

/-- **One page.** Take the page with a mover for every way of moving its rings about. (a) For any number of ways, answers and hours there is such a page, with some rings for the ways, a meter and a watch, and one launch on it: a run on the ways while the watch ticks, any tries at the meter,
a look at the watch, a second run on the ways, and the test. At the end the one book says that the first to try is the answer, and how many ticks went by, counted round the watch. And its bill is two, one for each way, and the score of the test after the two runs. (b) On the same page K1 to K5 and the closing theorem hold,
Bell's test scores 14/5, and three questions of two rings settle a state -/
theorem theorem27 (k A N m : ℕ) [NeZero N] (two : 2 ≤ N) (hm : 1 ≤ m) (hn : 1 ≤ n) : letI := aMoverForEverything
    type_of% (one_page_for_all k A N two (Movers.mv k)) ∧ ((Clauses1 n ∧ Clauses2 n ∧ Clauses3 n ∧ Clauses4 m n ∧ ∀ (N : ℕ) (E : Event n), Clauses5 n N E) ∧ ClosingClauses) ∧
      bell twoPairs askZ askX askUp askDown = 14 / 5 ∧ type_of% (Three.three_questions_settle (joined 2)) :=
  letI := aMoverForEverything
  ⟨one_page_for_all k A N two (Movers.mv k), theorem20 hm hn, (theorem26 (m := 1) (n := 1)).1.2.2.2.2, Three.three_questions_settle (joined 2)⟩

end MainPaper

#print axioms MainPaper.theorem14
#print axioms MainPaper.theorem16
#print axioms MainPaper.theorem21
#print axioms MainPaper.theorem23
#print axioms MainPaper.theorem24
#print axioms MainPaper.theorem27
