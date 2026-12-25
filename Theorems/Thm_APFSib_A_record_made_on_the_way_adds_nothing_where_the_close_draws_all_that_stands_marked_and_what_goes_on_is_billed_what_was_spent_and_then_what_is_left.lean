/-
name: APFSib_A_record_made_on_the_way_adds_nothing_where_the_close_draws_all_that_stands_marked_and_what_goes_on_is_billed_what_was_spent_and_then_what_is_left
title: A record made on the way adds nothing where the close draws all that stands marked and what goes on is billed what was spent and then what is left
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 A run leaves an output alone exactly when a record of it never adds to what the run is billed. No history is billed more than one whole drawing. A close that draws only the rings that are left has the record on top, counted alike in every launch. If every hold there is is the context's own, all that can be asked of the rings that are left can be asked by going on.
 Proved here: reach_app, reach_draws, reach_drawing, reach_close, every_record_stands, reach_runs, a_record_on_the_way_adds_nothing, no_history_is_billed_more, what_a_record_adds, else_it_is_put_out, the_strict_rule_in_bills, otherwise_one_unit_more, the_strict_rule_in_bills_of_many, marks_of_what_is_left, reach_steps, the_bill_of_what_goes_on, net_in_whole_bills, the_score_of_whole_bills, the_share_of_whole_bills, all_that_is_left_can_be_asked.
note: Sib 702, passed by Auditor 338 for the represented history of each launch. Each launch begins with nothing recorded and pays for its own record. A run is judged when it is done. The one unit more is what a record would add to a run that the strict rule does not let be done. A drawing that fails is no drawing. For a share to be read as a share, the price, N and L must be positive and the state left not nought. A companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world: record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AHistoryOfRunsAndDrawingsWithItsBookAndItsBillAndTheSharesOfWholeBills
import Theorems.Thm_APFSib_What_is_left_is_in_the_class_after_every_set_of_records_exactly_when_every_hold_there_is_is_one_of_the_contexts_own
import Definitions.Def_APFSib_WhatIsStillInHoldOnceSomeOutputsOfAContextAreRecorded

set_option autoImplicit false

namespace APFSib.ItsOwnStates

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike through

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open APFSib.ClosingOnTheOccupant hiding share Question Asked Change paid sound fragment changes the_bills_say the_share_is_a_trace every_channel_is_approached every_measurement_is_approached every_change_is_a_channel the_far_end_as_ruled the_two_members_compose shares_of_each_multiply

open APFSib.EveryContext APFSib.AnyContext

open APFSib.DrawnOccupant (DataRun Settled' data testsOf they_test MarksAll settled_by_the_readings)

open APFSib.StandsFor (Own nothing words one_matrix own_of own_family words_there nothing_num sum_times one_effect effect_herm rests_goes_with_effects)

open scoped ComplexOrder

variable {n k : ℕ} {F : Context n} {K : Finset (Rd n)}

theorem reach_app (a b : List (Act F)) (s : Stand F) : reach (a ++ b) s = reach b (reach a s) := by simp [reach]

theorem reach_draws (l : List (Rd n)) (s : Stand F) : reach (l.map Act.draw) s = (s.1, s.2 ∪ l.toFinset.filter fun i => F.reads s.1 i = true) := by
  induction l generalizing s with
  | nil => simp [reach]
  | cons o l ih =>
    rw [List.map_cons, show reach (Act.draw o :: l.map Act.draw) s = reach (l.map Act.draw) (go (.draw o) s) from rfl, ih]
    refine Prod.ext rfl ?_
    ext i
    have m : ∀ (A : Finset (Rd n)), (i ∈ A.filter fun i => F.reads s.1 i = true) ↔ i ∈ A ∧ F.reads s.1 i = true := fun A => Finset.mem_filter
    have g : (go (Act.draw o) s).1 = s.1 := rfl
    have w : i ∈ (go (Act.draw o) s).2 ↔ i ∈ s.2 ∨ (i = o ∧ F.reads s.1 o = true) := by
      show (i ∈ if F.reads s.1 o = true then insert o s.2 else s.2) ↔ _
      by_cases c : F.reads s.1 o = true
      · rw [if_pos c, Finset.mem_insert]; tauto
      · rw [if_neg c]; tauto
    rw [g, Finset.mem_union, Finset.mem_union, m, m, w, List.toFinset_cons, Finset.mem_insert]
    constructor
    · rintro ((h | ⟨rfl, h⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl rfl, h⟩
      · exact Or.inr ⟨Or.inr h.1, h.2⟩
    · rintro (h | ⟨rfl | h, d⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨rfl, d⟩)
      · exact Or.inr ⟨h, d⟩

theorem reach_drawing (O : Finset (Rd n)) (s : Stand F) : reach (drawing O) s = (s.1, s.2 ∪ O.filter fun i => F.reads s.1 i = true) := by rw [drawing, reach_draws, Finset.toList_toFinset]

theorem reach_close (s : Stand F) : reach close s = (s.1, s.2 ∪ marked s.1) := reach_drawing _ _

/-- the strict rule keeps every record standing -/
theorem every_record_stands {h : List (Act F)} {s : Stand F} (g : Goes h s) (b : s.2 ⊆ marked s.1) : (reach h s).2 ⊆ marked (reach h s).1 := by
  induction h generalizing s with
  | nil => exact b
  | cons a h ih =>
    refine ih g.2 ?_
    cases a with
    | run u =>
      intro i hi
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (g.1 s.1 i hi).trans (Finset.mem_filter.1 (b hi)).2⟩
    | draw o =>
      show (if F.reads s.1 o = true then insert o s.2 else s.2) ⊆ marked s.1
      by_cases c : F.reads s.1 o = true
      · rw [if_pos c]; exact Finset.insert_subset (Finset.mem_filter.2 ⟨Finset.mem_univ _, c⟩) b
      · rw [if_neg c]; exact b

theorem reach_runs (h : List (Act F)) (x : F.X) (B B' : Finset (Rd n)) : (reach (runsOf h) (x, B')).1 = (reach h (x, B)).1 ∧ (reach (runsOf h) (x, B')).2 = B' := by
  induction h generalizing x B with
  | nil => exact ⟨rfl, rfl⟩
  | cons a h ih =>
    cases a with
    | run u => exact ih _ _
    | draw o => exact ih _ _

/-- **1. A record made on the way adds nothing.** Take any history that keeps the strict rule, and draw at the close all that stands marked. It is billed for what stands marked at the end, and
that is what its runs alone are billed, tested so -/
theorem a_record_on_the_way_adds_nothing (eps : ℝ) {h : List (Act F)} {x : F.X} (g : Goes h (x, ∅)) :
    billed eps (h ++ close) x = eps * ((marked (reach h (x, ∅)).1).card : ℝ) ∧ billed eps (h ++ close) x = billed eps (runsOf h ++ close) x := by
  have a : billed eps (h ++ close) x = eps * ((marked (reach h (x, ∅)).1).card : ℝ) := by
    rw [billed, reach_app, reach_close, Finset.union_eq_right.2 (every_record_stands g (Finset.empty_subset _))]
  refine ⟨a, a.trans ?_⟩
  obtain ⟨p, q⟩ := reach_runs h x ∅ ∅
  rw [billed, reach_app, reach_close, q, p, Finset.empty_union]

/-- no history is billed more than the whole drawing. So room for one whole drawing is room for every history, records on the way and all -/
theorem no_history_is_billed_more {eps : ℝ} (he : 0 ≤ eps) (h : List (Act F)) (x : F.X) : billed eps h x ≤ eps * (2 * n) := by
  refine mul_le_mul_of_nonneg_left ?_ he
  have := Finset.card_le_univ (reach h (x, ∅)).2
  have c : Fintype.card (Rd n) = n * 2 := by simp [Rd]
  rw [c] at this
  exact_mod_cast (by omega : (reach h (x, ∅)).2.card ≤ 2 * n)

/-- what a record of `o` adds to the bill of the run `u`, from a state where `o` stands marked: nothing if the run leaves it marked there, and one unit if it doesn't -/
theorem what_a_record_adds (eps : ℝ) (u : Own F) (o : Rd n) {x : F.X} (hx : F.reads x o = true) :
    billed eps ([.draw o, .run u] ++ close) x = billed eps ([.run u] ++ close) x + if F.reads (F.run u.steps x) o = true then 0 else eps := by
  have a : reach ([.draw o, .run u] ++ close) (x, ∅) = (F.run u.steps x, {o} ∪ marked (F.run u.steps x)) := by
    rw [reach_app, reach_close]; simp [reach, go, hx]
  have b : reach ([.run u] ++ close) (x, ∅) = (F.run u.steps x, marked (F.run u.steps x)) := by rw [reach_app, reach_close]; simp [reach, go]
  rw [billed, billed, a, b]
  have m : o ∈ marked (F.run u.steps x) ↔ F.reads (F.run u.steps x) o = true := by simp [marked]
  show eps * (({o} ∪ marked (F.run u.steps x)).card : ℝ) = eps * ((marked (F.run u.steps x)).card : ℝ) + _
  by_cases c : F.reads (F.run u.steps x) o = true
  · rw [if_pos c, add_zero, Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 (m.2 c))]
  · rw [if_neg c, ← Finset.insert_eq, Finset.card_insert_of_notMem fun h => c (m.1 h)]
    push_cast; ring

/-- a run that doesn't leave an output alone puts it out from some state where it stood marked -/
theorem else_it_is_put_out {u : Own F} {o : Rd n} (h : ¬ Leaves u {o}) : ∃ x : F.X, F.reads x o = true ∧ F.reads (F.run u.steps x) o = false := by
  classical
  obtain ⟨H, hH⟩ := its_hold u
  obtain ⟨s, b⟩ := o
  by_contra no
  have no' : ∀ r : Outs n, r (s, b) = true → H.act r (s, b) = true := fun r hr => by
    obtain ⟨x, rfl⟩ := F.every r
    rw [← hH]
    by_contra c
    exact no ⟨x, hr, by simpa using c⟩
  have h1 := no' (fun _ => true) rfl
  have h2 := no' (fun q => decide (q = (s, b))) (by simp)
  simp only [Hold.act, mono] at h1 h2
  have c : (xor (H.c s) (b && H.b s)) = false := by simpa using h1
  rw [c, Bool.xor_false, decide_eq_true_eq] at h2
  refine h fun x i hi => ?_
  rw [Finset.mem_singleton.1 hi, hH]
  simp only [Hold.act, mono]
  rw [c, Bool.xor_false, h2]

/-- **2. The strict rule, said in bills.** A run leaves an output alone, whatever the rings read, exactly when a record of that output never adds to what the run is billed -/
theorem the_strict_rule_in_bills {eps : ℝ} (he : 0 < eps) (u : Own F) (o : Rd n) :
    Leaves u {o} ↔ ∀ x : F.X, F.reads x o = true → billed eps ([.draw o, .run u] ++ close) x = billed eps ([.run u] ++ close) x := by
  constructor
  · intro h x hx
    rw [what_a_record_adds eps u o hx, if_pos ((h x o (Finset.mem_singleton_self _)).trans hx), add_zero]
  · intro h
    by_contra c
    obtain ⟨x, hx, hu⟩ := else_it_is_put_out c
    have := h x hx
    rw [what_a_record_adds eps u o hx, if_neg (by simp [hu])] at this
    linarith

/-- and otherwise it adds one unit, from some state -/
theorem otherwise_one_unit_more (eps : ℝ) {u : Own F} {o : Rd n} (h : ¬ Leaves u {o}) :
    ∃ x : F.X, F.reads x o = true ∧ billed eps ([.draw o, .run u] ++ close) x = billed eps ([.run u] ++ close) x + eps := by
  obtain ⟨x, hx, hu⟩ := else_it_is_put_out h
  exact ⟨x, hx, by rw [what_a_record_adds eps u o hx, if_neg (by simp [hu])]⟩

/-- said of many records: each by itself -/
theorem the_strict_rule_in_bills_of_many {eps : ℝ} (he : 0 < eps) (u : Own F) (K : Finset (Rd n)) :
    Leaves u K ↔ ∀ o ∈ K, ∀ x : F.X, F.reads x o = true → billed eps ([.draw o, .run u] ++ close) x = billed eps ([.run u] ++ close) x := by
  rw [← show (∀ o ∈ K, Leaves u {o}) ↔ Leaves u K from ⟨fun h x i hi => h i hi x i (Finset.mem_singleton_self _), fun h o ho x i hi => by rw [Finset.mem_singleton.1 hi]; exact h x o ho⟩]
  exact forall₂_congr fun o _ => the_strict_rule_in_bills he u o

variable {e : Fin k ≃ {r : Fin n // Open K r}} {x₀ : F.X}

theorem marks_of_what_is_left (z : (afterRecords F K e x₀).X) : ((openOnes K).filter fun i => F.reads z.1 i = true).card = (marked z).card := by
  classical
  refine (Finset.card_bij (fun (q : Rd k) _ => ((e q.1).1, q.2)) ?_ ?_ ?_).symm
  · intro q hq
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (e q.1).2⟩, (Finset.mem_filter.1 hq).2⟩
  · intro p _ q _ h
    obtain ⟨a, b⟩ := Prod.mk.inj h
    exact Prod.ext (e.injective (Subtype.ext a)) b
  · intro i hi
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hi
    have c : Open K i.1 := (Finset.mem_filter.1 a).2
    refine ⟨(e.symm ⟨i.1, c⟩, i.2), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    show F.reads z.1 ((e (e.symm ⟨i.1, c⟩)).1, i.2) = true
    simpa using b

theorem reach_steps (l : List (afterRecords F K e x₀).Step) (x : (afterRecords F K e x₀).X) :
    Goes (l.map (fun s => Act.run s.1) ++ drawing (openOnes K)) (x.1, K) ∧ reach (l.map fun s => Act.run s.1) (x.1, K) = (((afterRecords F K e x₀).run l x).1, K) := by
  have last : ∀ (l : List (Rd n)) (s : Stand F), Goes (l.map Act.draw) s := fun l => by
    induction l with
    | nil => exact fun _ => trivial
    | cons o l ih => exact fun s => ⟨trivial, ih _⟩
  induction l generalizing x with
  | nil => exact ⟨last _ _, rfl⟩
  | cons s l ih =>
    obtain ⟨a, b⟩ := ih ((afterRecords F K e x₀).does s x)
    exact ⟨⟨s.2, a⟩, b⟩

/-- **3. What goes on is billed what was spent, and then what is left is billed on a page of its own** -/
theorem the_bill_of_what_goes_on (eps : ℝ) (hK : ∀ i ∈ K, F.reads x₀ i = true) (l : List (afterRecords F K e x₀).Step) (x : (afterRecords F K e x₀).X) :
    billed eps (goingOn l) x.1 = eps * K.card + eps * ((marked ((afterRecords F K e x₀).run l x)).card : ℝ) := by
  classical
  have first : reach (drawing K) (x.1, (∅ : Finset (Rd n))) = (x.1, K) := by
    rw [reach_drawing]
    refine Prod.ext rfl ?_
    rw [Finset.empty_union]
    exact Finset.filter_true_of_mem fun i hi => (x.2 i hi).trans (hK i hi)
  have dis : Disjoint K ((openOnes K).filter fun i => F.reads ((afterRecords F K e x₀).run l x).1 i = true) :=
    Finset.disjoint_left.2 fun i hi h => (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).2 i.2 hi
  rw [billed, goingOn, reach_app, first, reach_app, (reach_steps l x).2, reach_drawing, Finset.card_union_of_disjoint dis, marks_of_what_is_left]
  push_cast; ring

/-- the net bill of what is left, read off the whole history: less what was spent, and less half of what drawing all that is left would be billed -/
theorem net_in_whole_bills (eps : ℝ) (hK : ∀ i ∈ K, F.reads x₀ i = true) (l : List (afterRecords F K e x₀).Step) (x z : Seen (afterRecords F K e x₀)) (hz : z.1 = (afterRecords F K e x₀).run l x.1) :
    net eps z = billed eps (goingOn l) x.1.1 - eps * K.card - eps * k := by
  rw [the_bill_of_what_goes_on eps hK l x.1, net, ← hz, show standing z = marked z.1 from rfl]; ring

theorem the_score_of_whole_bills (eps : ℝ) (hK : ∀ i ∈ K, F.reads x₀ i = true) (T : Tests' (afterRecords F K e x₀)) (E : List (Seen (afterRecords F K e x₀))) (S : List (Own (afterRecords F K e x₀)))
    (P : List (Seen (afterRecords F K e x₀))) : wholeScore eps T E S P = score eps T E S P := by
  rw [wholeScore, score]
  congr 1
  refine List.flatMap_congr fun a _ => List.flatMap_congr fun u _ => List.map_congr_left fun x _ => ?_
  exact (net_in_whole_bills eps hK _ x _ (run_app u.steps (T.test a.reads).steps x.1).symm).symm

/-- **3. So every share of whole bills is a share of what is left,** with what was spent on the records counted in -/
theorem the_share_of_whole_bills (eps : ℝ) (hK : ∀ i ∈ K, F.reads x₀ i = true) (T : Tests' (afterRecords F K e x₀)) (N L : ℕ) (E : List (List (Own (afterRecords F K e x₀))))
    (G : List (List (Seen (afterRecords F K e x₀)))) : wholeShare eps T N L E G = shareOf eps T N L E G := by
  simp only [wholeShare, wholeOwn, shareOf, own, the_score_of_whole_bills eps hK]

/-- **All that can be asked of the rings that are left can be asked by going on,** and in whole bills, if every hold there is is one of the context's own -/
theorem all_that_is_left_can_be_asked (hk : 0 < k) (hK : ∀ i ∈ K, F.reads x₀ i = true) (all : ∀ w : List (RMove n), Has F (ract w)) :
    (∀ G' : Lines.KeptApart k, ∃ G : State (afterRecords F K e x₀), densityOf G.1 = Lines.densityOf G'.1) ∧
    ∀ (m N L : ℕ), 1 ≤ N → 1 ≤ L → ∀ M' : Fin m → Lines.Ev k, ∃ c : ℕ, 1 ≤ c ∧ ∃ M : Fin m → List (List (Own (afterRecords F K e x₀))), ∀ o,
      ∀ (eps eps' : ℝ), 0 < eps → 0 < eps' → ∀ (T : Tests' (afterRecords F K e x₀)) (T' : Outs k → DataRun k), MarksAll T' → ∀ (G : State (afterRecords F K e x₀)) (G' : Lines.KeptApart k),
        densityOf G.1 = Lines.densityOf G'.1 → wholeShare eps T N (c * L) (M o) G.1 = Lines.shareOf eps' T' N L (M' o) G'.1 := by
  obtain ⟨a, b⟩ := it_does_as_much hk (in_the_class_after_every_record_exactly_when_it_has_every_hold.2 all K k e x₀)
  refine ⟨a, fun m N L hN hL M' => ?_⟩
  obtain ⟨c, hc, M, h⟩ := b m N L hN hL M'
  exact ⟨c, hc, M, fun o eps eps' he he' T T' hT G G' d => by rw [the_share_of_whole_bills eps hK]; exact (h o).shares eps eps' he he' T T' hT G G' d⟩

end APFSib.ItsOwnStates
