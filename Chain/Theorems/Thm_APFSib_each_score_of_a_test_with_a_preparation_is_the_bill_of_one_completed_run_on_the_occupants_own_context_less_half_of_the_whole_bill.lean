/-
name: APFSib_each_score_of_a_test_with_a_preparation_is_the_bill_of_one_completed_run_on_the_occupants_own_context_less_half_of_the_whole_bill
title: Each score of a test with a preparation is the bill of one completed run on the occupant's own context, less half of the whole bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 22 December 2026, 08:50 Pacific (Closet b482ae941), on the author's word to Sib of 08:38 Pacific: "Yes - let's finish k1"; research,
 carried by the builder under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1, 2. The score of a test and a preparation counts the occupant's distinctions that the two read alike, less the number of rings. On any occupant of
    row 4051 it is that, times the cost.
 3 to 5. A test of an object is any run of holds that brings the object to where every listed output reads marked. Every reading has one, of one
    hold, and is reached from the seat by one. Whichever test is run, as many outputs read marked at its end as the two have alike.
 6. On the rebuilt occupant every object with no record kept is made from its seat by a hold, at no cost.
 7. The completed run does the holds and draws what then reads marked. It is there from every such object, is inside the capacity, keeps no record
    until it draws, and pays epsilon for each output drawn.
 8. The score that the occupant's own kept records give is what that one run pays, less half of the whole bill, whichever test is run.
 9. A preparation passes the whole of a test exactly when it is the object the test is of.
 10. On any context where each rearrangement of the rings read is a hold that runs, the tests run, keep no record and cost nothing.
note: In 10 it is supposed that each rearrangement is a hold there; the rebuilt occupant shows it. Preparations and tests are the objects with no record kept. Ring 0 is left alone by every test. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_CompletedRunsOnAnOccupantWhatTwoReadingsHaveAlikeATestOfAnObjectAndTheRunThatDrawsWhatReadsMarked

set_option autoImplicit false

namespace APFSib.K1Experiments

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable

variable {n : ℕ}

theorem alike_eq_sum (a b : Outs n) :
    (alike a b : ℝ) = ∑ r : Fin n, ((if a (r, false) = b (r, false) then 1 else 0) + if a (r, true) = b (r, true) then 1 else 0) := by
  unfold alike
  rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_bool]
  push_cast
  ring

/-- **1. The score of two full readings is the number of outputs they read alike, less the number of rings.** -/
theorem the_score_counts_what_is_read_alike (a b : Outs n) : score (phases a) (phases b) = (alike a b : ℝ) - n := by
  have h : ∀ r : Fin n, (star (phases a r) * phases b r).re =
      ((if a (r, false) = b (r, false) then 1 else 0) + if a (r, true) = b (r, true) then 1 else 0) - (1 : ℝ) := by
    intro r
    unfold phases
    cases a (r, false) <;> cases a (r, true) <;> cases b (r, false) <;> cases b (r, true) <;> norm_num [ph]
  rw [score_eq, alike_eq_sum]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- **2. On any occupant.** Where a completed score is `c` times the score of the readings, as it is on every occupant
of row 4051, it is `c` times the number of the occupant's distinctions that the test and the preparation read alike,
less the number of rings. By which side a distinction is listed makes no difference. -/
theorem on_any_occupant_the_score_counts_its_distinctions {Q T : Type*} (side : T → Q → Bool) (out : Fin n × Bool → T)
    (s : Fin n × Bool → Bool) (sc : Q → Q → ℝ) (c : ℝ)
    (h : ∀ e q, sc e q = c * score (phases (readOf side out s e)) (phases (readOf side out s q))) (e q : Q) :
    sc e q = c * (((Finset.univ.filter fun i => side (out i) e = side (out i) q).card : ℝ) - n) := by
  rw [h, the_score_counts_what_is_read_alike]
  unfold alike readOf
  simp only [Bool.xor_left_inj]

/-- **3. A hold of the rings read keeps how many outputs two readings have alike.** -/
theorem a_hold_keeps_what_is_alike (h : Hold n) (a b : Outs n) : alike (h.act a) (h.act b) = alike a b := by
  unfold alike
  refine Finset.card_equiv
    { toFun := fun p => (h.σ p.1, xor p.2 (h.b p.1))
      invFun := fun p => (h.σ.symm p.1, xor p.2 (h.b (h.σ.symm p.1)))
      left_inv := fun p => by simp
      right_inv := fun p => by simp } fun p => ?_
  simp [Hold.act, mono]

theorem holds_keep_what_is_alike (l : List (Hold n)) (a b : Outs n) : alike (doneTo l a) (doneTo l b) = alike a b := by
  induction l generalizing a b with
  | nil => rfl
  | cons h l ih => exact (ih _ _).trans (a_hold_keeps_what_is_alike h a b)

/-- **4. Every reading has a test,** of one hold; and every reading is reached from the seat by one hold. -/
theorem every_reading_has_a_test (e : Outs n) : Tests [toSeat e] e := by
  funext p; obtain ⟨r, x⟩ := p
  show (toSeat e).act e (r, x) = true
  cases h0 : e (r, false) <;> cases h1 : e (r, true) <;> cases x <;> simp [toSeat, Hold.act, mono, h0, h1]

theorem every_reading_is_reached_from_the_seat (v : Outs n) : (fromSeat v).act (fun _ => true) = v := by
  funext p; obtain ⟨r, x⟩ := p
  cases h0 : v (r, false) <;> cases h1 : v (r, true) <;> cases x <;> simp [fromSeat, Hold.act, mono, h0, h1]

/-- **5. Whichever test of `e` is run on `p`, as many outputs read marked at its end as `e` and `p` have alike.** -/
theorem what_reads_marked_at_the_end (l : List (Hold n)) (e p : Outs n) (t : Tests l e) :
    (marked (doneTo l p)).card = alike e p := by
  rw [← holds_keep_what_is_alike l e p, t]
  unfold marked alike
  exact congrArg Finset.card (Finset.filter_congr fun i _ => eq_comm)

theorem after_draws (l : List (Hold n)) (w : Word Fr n n) : drawn (after l w) = drawn w := by
  induction l with
  | nil => rfl
  | cons h l ih => exact ih

variable (m : Made)

/-- Holds run from any state with no record kept, and keep none. -/
theorem holds_run (l : List (Hold n)) (x : StM m n) (hx : x.2 = ∅) :
    ∃ z : StM m n, z.2 = ∅ ∧ readAgainst (m.outs n z.1) = doneTo l (readAgainst (m.outs n x.1)) ∧
      ∀ (w : Word Fr n n) (y : StM m n), Executes (stepM m) w z y → Executes (stepM m) (after l w) x y := by
  induction l generalizing x with
  | nil => exact ⟨x, hx, rfl, fun _ _ h => h⟩
  | cons h l ih =>
      obtain ⟨z, h1, h2, h3⟩ := ih (m.act n (lift h) x.1, x.2) hx
      refine ⟨z, h1, ?_, fun w y hy => ⟨_, ⟨rfl, fun o ho => ?_⟩, h3 w y hy⟩⟩
      · rw [h2]
        show doneTo l (readAgainst (m.outs n (m.act n (lift h) x.1))) = doneTo l (h.act (readAgainst (m.outs n x.1)))
        rw [m.acts, a_lifted_hold_acts_on_the_readings]
      · rw [hx] at ho; exact absurd ho (Finset.notMem_empty o)

theorem drawings_run (l : List (Rd n)) (x : StM m n) (h : ∀ o ∈ l, readAgainst (m.outs n x.1) o = true) :
    ∃ y : StM m n, Executes (stepM m) (drawAll l) x y ∧ y.1 = x.1 ∧ y.2 = l.toFinset ∪ x.2 := by
  induction l generalizing x with
  | nil => exact ⟨x, rfl, rfl, by simp⟩
  | cons o l ih =>
      obtain ⟨y, hy, e, b⟩ := ih (x.1, insert o x.2) fun q hq => h q (List.mem_cons_of_mem _ hq)
      refine ⟨y, ⟨_, ⟨rfl, h o List.mem_cons_self⟩, hy⟩, e, ?_⟩
      rw [b]; ext q; simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]; tauto

variable (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

/-- With no record kept on either, two states that read alike are one object. -/
theorem what_reads_alike_is_one_object (x y : StM m n) (hx : x.2 = ∅) (hy : y.2 = ∅)
    (h : readAgainst (m.outs n x.1) = readAgainst (m.outs n y.1)) :
    APFB01.physicalClass (CtM m eps C n) x = APFB01.physicalClass (CtM m eps C n) y := by
  have knocks : ∀ (k : ℕ) (x : StM m n), ∃ z : StM m n, m.outs n z.1 = cknock^[k] (m.outs n x.1) ∧ z.2 = x.2 ∧
      APFB01.physicalClass (CtM m eps C n) z = APFB01.physicalClass (CtM m eps C n) x := by
    intro k x
    induction k with
    | zero => exact ⟨x, rfl, rfl, rfl⟩
    | succ k ih =>
        obtain ⟨z, h1, h2, h3⟩ := ih
        refine ⟨(m.act n (commonHold (n + 1)) z.1, z.2), ?_, h2, (the_common_knock_leaves_the_object m eps C n z).trans h3⟩
        rw [m.acts, the_common_hold_is_the_common_knock, h1, Function.iterate_succ_apply']
  obtain ⟨k, a0, a1⟩ := some_common_knocks_bring_a_ring_to_its_first_state (m.outs n x.1)
  obtain ⟨k', b0, b1⟩ := some_common_knocks_bring_a_ring_to_its_first_state (m.outs n y.1)
  obtain ⟨u, u1, u2, u3⟩ := knocks k x
  obtain ⟨v, v1, v2, v3⟩ := knocks k' y
  rw [← u3, ← v3]
  refine the_outputs_and_the_records_are_all_there_is m eps C n u v (Prod.ext ?_ (by show u.2 = v.2; rw [u2, v2, hx, hy]))
  show m.outs n u.1 = m.outs n v.1
  have ru : readAgainst (m.outs n u.1) = readAgainst (m.outs n v.1) := by
    rw [u1, v1, reading_after_any_common_knocks, reading_after_any_common_knocks, h]
  have fu := (read_against_one_more_ring_the_common_knock_changes_nothing (m.outs n u.1)).2.2 (by rw [u1]; exact a0) (by rw [u1]; exact a1)
  have fv := (read_against_one_more_ring_the_common_knock_changes_nothing (m.outs n v.1)).2.2 (by rw [v1]; exact b0) (by rw [v1]; exact b1)
  funext p
  obtain ⟨r, b⟩ := p
  refine Fin.cases ?_ (fun r => ?_) r
  · cases b
    · rw [u1, v1, a0, b0]
    · rw [u1, v1, a1, b1]
  · exact (fu (r, b)).symm.trans ((congrFun ru (r, b)).trans (fv (r, b)))

/-- **6. Every preparation is made from the seat, for nothing.** Any object of the context with no record kept is where
some hold leads from the occupant's seat; the run keeps no record and costs nothing. -/
theorem every_preparation_is_made_from_the_seat (x : StM m n) (hx : x.2 = ∅) :
    ∃ (l : List (Hold n)) (y : StM m n), Executes (stepM m) (after l (Word.nil n)) (seatM m n) y ∧ y.2 = ∅ ∧
      drawn (after l (Word.nil n)) = ∅ ∧ calibration eps n (resource n ⟨n, after l (Word.nil n)⟩) = 0 ∧
      APFB01.physicalClass (CtM m eps C n) y = APFB01.physicalClass (CtM m eps C n) x := by
  obtain ⟨z, h1, h2, h3⟩ := holds_run m [fromSeat (readAgainst (m.outs n x.1))] (seatM m n) rfl
  have d : drawn (after [fromSeat (readAgainst (m.outs n x.1))] (Word.nil n)) = ∅ := after_draws _ _
  refine ⟨_, z, h3 (Word.nil n) z rfl, h1, d, by rw [bill, d]; simp, what_reads_alike_is_one_object m eps C z x h1 hx ?_⟩
  rw [h2]
  show (fromSeat _).act (readAgainst (m.outs n (seatM m n).1)) = _
  rw [show readAgainst (m.outs n (seatM m n).1) = fun _ => true from funext fun o => seatM_reads m n o]
  exact every_reading_is_reached_from_the_seat _

theorem testWord_draws (l : List (Hold n)) (S : Finset (Rd n)) : drawn (testWord l S) = S := by
  rw [testWord, after_draws, drawn_drawAll, Finset.toList_toFinset]

include hC in
/-- **7. The completed run.** Let `x` be a preparation with no record kept, and `l` any holds. The run does the holds and
draws every output that then reads marked. It is there; it is inside the capacity; until it draws, no record is kept; at
its end the records kept are those and no others, and no other output can be drawn; its bill is `eps` for each. -/
theorem the_completed_run (l : List (Hold n)) (x : StM m n) (hx : x.2 = ∅) :
    let S := marked (doneTo l (readAgainst (m.outs n x.1)))
    (∃ z y : StM m n, z.2 = ∅ ∧ Executes (stepM m) (after l (Word.nil n)) x z ∧ Executes (stepM m) (testWord l S) x y ∧
      y.2 = S ∧ ∀ o, o ∉ S → readAgainst (m.outs n y.1) o = false) ∧
    CtM m eps C n x ⟨n, testWord l S⟩ ∧ calibration eps n (resource n ⟨n, testWord l S⟩) = eps * S.card := by
  intro S
  obtain ⟨z, h1, h2, h3⟩ := holds_run m l x hx
  obtain ⟨y, hy, e, b⟩ := drawings_run m S.toList z fun o ho => by
    rw [h2]; exact (Finset.mem_filter.1 (Finset.mem_toList.1 ho)).2
  have cost : calibration eps n (resource n ⟨n, testWord l S⟩) = eps * S.card := by rw [bill, testWord_draws]
  refine ⟨⟨z, y, h1, h3 _ z rfl, h3 _ y hy, by rw [b, h1, Finset.toList_toFinset, Finset.union_empty], fun o ho => ?_⟩,
    ⟨⟨y, h3 _ y hy⟩, ?_⟩, cost⟩
  · rw [e, h2]
    exact Bool.eq_false_iff.2 fun t => ho (Finset.mem_filter.2 ⟨Finset.mem_univ _, t⟩)
  · rw [cost]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ bot_le) (hC n)
    have : S.card ≤ 2 * n := (Finset.card_le_univ S).trans (by simp [mul_comm])
    exact_mod_cast this

theorem theScore_eq (heps : 0 < eps) (hn : 1 ≤ n) (x y : StM m n) :
    theScore m eps C hC (APFB01.physicalClass _ x) (APFB01.physicalClass _ y) =
      eps * score (phases (readAgainst (m.outs n x.1))) (phases (readAgainst (m.outs n y.1))) := by
  obtain ⟨_, _, _, _, _, h, _⟩ := APFAuditor.Table277.joined (n := n) m eps C hC heps hn ⟨0, hn⟩
  have r : ∀ x : StM m n, readOf (fun (t : TkM m eps C hC n) q => t.1 q) (tkM m eps C hC n) (fun _ => false)
      (APFB01.physicalClass _ x) = readAgainst (m.outs n x.1) := fun x => funext fun i => by
    show xor _ false = _
    rw [Bool.xor_false]; exact tkM_reads m eps C hC n i x
  show completedScore _ _ _ _ _ _ _ _ _ _ = _
  unfold completedScore
  rw [r, r]
  exact h.1 _ _

/-- **8. The score is the bill of one completed run, less half of the whole bill.** Take any preparation `x` and any
object `e` of the context, with no record kept, and any test of `e`. Run the test on `x`, and draw what then reads
marked. The score that the occupant's own kept records give to `e` with `x` is what that one run pays, less `n eps`,
which is half of what the occupant's whole drawing pays. It does not depend on which test of `e` is run. -/
theorem the_score_is_the_bill_of_one_completed_run (heps : 0 < eps) (hn : 1 ≤ n) (e x : StM m n) (l : List (Hold n))
    (t : Tests l (readAgainst (m.outs n e.1))) :
    theScore m eps C hC (APFB01.physicalClass _ e) (APFB01.physicalClass _ x) =
      (calibration eps n (resource n ⟨n, testWord l (marked (doneTo l (readAgainst (m.outs n x.1))))⟩) : ℝ) -
        (calibration eps n (resource n (whole n).val) : ℝ) / 2 := by
  rw [theScore_eq m eps C hC heps hn, the_score_counts_what_is_read_alike, bill, testWord_draws,
    what_reads_marked_at_the_end l _ _ t, the_whole_reading_costs_two_epsilon_a_ring]
  push_cast
  ring

include hC in
/-- **9. A preparation passes the whole of a test exactly when it is the object the test is of.** -/
theorem it_passes_whole_exactly_when_it_is_that_object (e x : StM m n) (he : e.2 = ∅) (hx : x.2 = ∅) (l : List (Hold n))
    (t : Tests l (readAgainst (m.outs n e.1))) :
    marked (doneTo l (readAgainst (m.outs n x.1))) = Finset.univ ↔
      APFB01.physicalClass (CtM m eps C n) e = APFB01.physicalClass (CtM m eps C n) x := by
  have key : marked (doneTo l (readAgainst (m.outs n x.1))) = Finset.univ ↔
      readAgainst (m.outs n e.1) = readAgainst (m.outs n x.1) := by
    rw [← Finset.card_eq_iff_eq_univ, what_reads_marked_at_the_end l _ _ t]
    unfold alike
    rw [Finset.card_eq_iff_eq_univ, Finset.filter_eq_self]
    exact ⟨fun h => funext fun i => h i (Finset.mem_univ i), fun h i _ => congrFun h i⟩
  rw [key]
  refine ⟨what_reads_alike_is_one_object m eps C e x he hx, fun h => funext fun o => ?_⟩
  rw [← tkM_reads m eps C hC n o e, ← tkM_reads m eps C hC n o x, h]

section AnyOccupant

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
  [∀ g, DecidableEq (Record g)]

/-- **10. On any context where each rearrangement of the rings read is a hold that runs,** each test is one process that
runs from every state with nothing kept, keeps no record, costs nothing (B06, sentence 7), and does to the reading what
its holds do. `bare` says that a state has no record kept. P2 says what a hold does and that it keeps no record. That
each of these rearrangements is a hold there is supposed here; the rebuilt occupant shows it. -/
theorem on_any_occupant_the_tests_run (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g) (calibration : (g : Context) → R g → NNReal)
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g)) (epsilon : Context → ℝ)
    (h7 : Sentence7 resource calibration keptFrag epsilon) (g : Context) (rings : Raw g → Outs (n + 1))
    (bare : Raw g → Prop)
    (P2 : ∀ h : Hold n, ∃ f : Frag g g, keptFrag g g g f = ∅ ∧ ∀ x, bare x →
      ∃ y, step g g f x y ∧ bare y ∧ readAgainst (rings y) = h.act (readAgainst (rings x))) (l : List (Hold n)) :
    ∃ W : Word Frag g g, keptByFragments keptFrag g W = ∅ ∧ calibration g (resource g ⟨g, W⟩) = 0 ∧
      ∀ x, bare x → ∃ y, Executes step W x y ∧ bare y ∧ readAgainst (rings y) = doneTo l (readAgainst (rings x)) := by
  have run : ∃ W : Word Frag g g, keptByFragments keptFrag g W = ∅ ∧
      ∀ x, bare x → ∃ y, Executes step W x y ∧ bare y ∧ readAgainst (rings y) = doneTo l (readAgainst (rings x)) := by
    induction l with
    | nil => exact ⟨Word.nil g, by simp [keptByFragments], fun x hx => ⟨x, rfl, hx, rfl⟩⟩
    | cons h l ih =>
        obtain ⟨W, hW, runs⟩ := ih
        obtain ⟨f, hf, does⟩ := P2 h
        refine ⟨Word.cons f W, by simp [keptByFragments, hf, hW], fun x hx => ?_⟩
        obtain ⟨z, h1, h2, h3⟩ := does x hx
        obtain ⟨y, h4, h5, h6⟩ := runs z h2
        exact ⟨y, ⟨z, h1, h4⟩, h5, by rw [h6, h3]; rfl⟩
  obtain ⟨W, hW, runs⟩ := run
  refine ⟨W, hW, ?_, runs⟩
  have b := (h7 g).2 ⟨g, W⟩
  rw [show keptByFragments keptFrag g W = ∅ from hW] at b
  simpa using b

end AnyOccupant

end APFSib.K1Experiments
