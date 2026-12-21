/-
APF Foundation Ledger, research row (session EthanBrooke-01WrrBvu, the builder, 2026-12-21; not gated, not reviewed)
name: APFBuilder_K1_on_held_rings_from_B06s_proposed_form_where_the_holds_keep_K1s_table_it_is_a_positive_multiple_of_the_occupants_score_and_meets_K1s_typed_hypotheses
title: K1 on held rings from B06's proposed form
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-12-21 15:28 Pacific: "Next let's finish k1". Paper 5 Supplement v7.33, lines 339 to 394 and
 3038 to 3041. Rows 906, 908, 1031 and 391; the proposed form of B06 with the bill on processes; ruling B; records
 109 (call 1), 110 (call 11), 112 (call 16), 144, 153, 168 and 193.
status: PROVED (standard axioms), of the hypotheses named in the note. Research, not certified.
statement: in words.
 1. Where the knock on each ring alone and the heading turn of each two rings keep a table with signs, the table being
    the same in either order, it is one number on the diagonal and nought off it. The two steps are the moves
    themselves, and are steps of record 193.
 2. Conversely, every rearrangement of the outputs keeps such a table.
 3. With records at one cost, each output party to one at least: the table read on two numbers is that cost, times a
    whole number of at least one, times the occupant's score.
 4. A linear exchange of the two boundary roles that carries each run's class as a preparation to its class as a test
    is the identity.
 5. A real combination of completed words has class nought exactly when every completed test scores it nought.
 6. One record each, and a process that draws nothing: each tested output needs a record of its own.
 7, 8. So K1's typed hypotheses hold of the table, as ruling B is typed (7), or on the records each output needs when it
    alone is drawn (8).
 9. Where the holds keep ruling B's table, the two tables are one.
 10. A model meets the premises together. 11. Control: with a shared record some hold does not keep the table.
 12. Two common knocks turn every output over. 13, 14. Read against one more ring of the same context, an output is
    unchanged by the common knock, and the holds of the other rings act on it as before.
 15. One more ring left alone, two matrices are one up to a number exactly when they are one.
 16. Control: where two outputs are never drawn together, ruling B's table as typed is not kept.
 17. A model with one output drawn at a time meets the premises of 8.
 18. K1 on held rings from B06's proposed form, in any context.
note: What it rests on, as hypotheses: B06's proposed form (PROPOSED, NOT CERTIFIED); that the outputs are tested
 distinctions of the context, each drawn by some process; that the holds keep K1's table with signs (records 110, 144,
 168, 193), which is ruled and not derived here. By 12, under record 153 the outputs must be read against something else
 the context holds; 13 and 14 show one more ring is enough. That they are so read is a reading, not derived here.
 It is said of a context of held rings, and of runs of knocks and exchanges.
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_K1OnHeldRingsHoldsThatKeepATableWithSignsTheRecordsAnOutputNeedsAndAnOutputReadAgainstOneMoreRing
import Theorems.Thm_APFSib_K1s_end_on_n_rings_the_occupants_score_of_a_test_on_a_preparation_meets_K1s_three_hypotheses_and_with_the_reading_across_the_common_knock_is_its_hermitian_product
import Theorems.Thm_APFSib_K1_on_records_on_n_rings_K1s_table_on_records_reads_the_score_exactly_when_no_record_has_two_outputs_and_each_has_equally_many_and_never_reads_the_knock
import Theorems.Thm_APFSib_record_193_on_n_held_rings_a_rearrangement_of_the_outputs_respects_the_common_knock_exactly_when_it_is_a_ring_permutation_with_each_ring_knocked_so_it_reaches_record_144s_moves
import Definitions.Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes
import Theorems.Thm_APFPaper5_K1_source_party_score_meets_K1

set_option autoImplicit false

namespace APFBuilder.K1OnHeldRings

open APFPaper5.K1 APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K1sTableOfOwnRecords APFSib.K2Readout
  APFOccupant.RingWords APFOccupant.RingWordsSpread APFSib.MobiusOccupant.ContextHoldReach Matrix

variable {n : ℕ}

theorem the_knock_as_a_ring_permutation_with_knocks (r : Fin n) (o : Outs n) :
    rearr (knockPerm r) (knockSign r) o = mono 1 (fun a => decide (a = r)) (fun a => decide (a = r)) o := by
  funext p; obtain ⟨a, x⟩ := p
  by_cases h : a = r <;> cases x <;> simp [rearr, mono, knockPerm, knockSign, h]

theorem the_heading_turn_as_a_ring_permutation_with_knocks (j k : Fin n) (o : Outs n) :
    rearr (turnPerm j k) (turnSign j) o = mono (Equiv.swap j k) (fun _ => false) (fun a => decide (a = j)) o := by
  funext p; obtain ⟨a, x⟩ := p
  cases x <;> simp [rearr, mono, turnPerm, turnSign]

/-- Both steps are record 193's: rearrangements of the outputs that respect the common knock. And they are the moves
themselves: on the rings' phases, the knock on ring `r` and the heading turn of `j` and `k`. -/
theorem the_two_steps_are_the_knock_on_one_ring_and_the_heading_turn (r j k : Fin n) (hjk : j ≠ k) :
    Respects (rearr (knockPerm r) (knockSign r)) ∧ Respects (rearr (turnPerm j k) (turnSign j)) ∧
      (∀ o : Outs n, phases (rearr (knockPerm r) (knockSign r) o) = D r *ᵥ phases o) ∧
      ∀ o : Outs n, phases (rearr (turnPerm j k) (turnSign j) o) = APFSib.HeadingTurn.headTurn j k *ᵥ phases o := by
  refine ⟨fun o => ?_, fun o => ?_, fun o => ?_, fun o => ?_⟩
  · rw [the_knock_as_a_ring_permutation_with_knocks, the_knock_as_a_ring_permutation_with_knocks]
    exact mono_respects _ _ _ o
  · rw [the_heading_turn_as_a_ring_permutation_with_knocks, the_heading_turn_as_a_ring_permutation_with_knocks]
    exact mono_respects _ _ _ o
  · rw [the_knock_as_a_ring_permutation_with_knocks, phases_mono, diag_P_one_knock]
  · rw [the_heading_turn_as_a_ring_permutation_with_knocks, phases_mono, diag_P_headTurn j k hjk]

/-- **1. The table is forced.** Where the knock on each ring alone and the heading turn of each two rings keep a table
that is the same in either order, the table is one number on the diagonal and nought off it. -/
theorem where_the_holds_keep_it_the_table_is_one_number_on_the_diagonal_and_nought_off_it
    (G : Fin n × Bool → Fin n × Bool → ℝ) (hs : ∀ i j, G i j = G j i)
    (hH : HoldsKeep G) (o₀ : Fin n × Bool) :
    ∀ o o', G o o' = if o = o' then G o₀ o₀ else 0 := by
  obtain ⟨hK, hE⟩ := hH
  have hd : ∀ r, G (r, true) (r, true) = G (r, false) (r, false) := fun r => by
    simpa [knockPerm, knockSign, sg] using hK r (r, false) (r, false)
  have h0 : ∀ r, G (r, false) (r, true) = 0 := fun r => by
    have h := hK r (r, false) (r, true)
    simp [knockPerm, knockSign, sg] at h
    have := hs (r, true) (r, false)
    linarith
  have hx : ∀ r r' x y, r ≠ r' → G (r, x) (r', y) = 0 := fun r r' x y hne => by
    have a := hK r (r, false) (r', y)
    have b := hK r (r, true) (r', y)
    simp [knockPerm, knockSign, sg, Ne.symm hne] at a b
    cases x <;> linarith
  have he : ∀ r r', G (r', false) (r', false) = G (r, false) (r, false) := fun r r' => by
    by_cases h : r = r'
    · rw [h]
    · simpa [turnPerm, turnSign, sg] using hE r r' h (r, false) (r, false)
  have hall : ∀ o, G o o = G o₀ o₀ := by
    rintro ⟨r, x⟩
    obtain ⟨r₀, x₀⟩ := o₀
    cases x <;> cases x₀ <;> (try simp only [hd]) <;> exact he _ _
  rintro ⟨r, x⟩ ⟨r', y⟩
  by_cases hr : r = r'
  · subst hr
    cases x <;> cases y <;> simp [hall, h0, hs (r, true) (r, false)]
  · rw [if_neg (fun h => hr (congrArg Prod.fst h))]
    exact hx r r' x y hr

/-- **2. Conversely** such a table is kept by every rearrangement of the outputs, turned over or not. -/
theorem such_a_table_is_kept_by_every_rearrangement (G : Fin n × Bool → Fin n × Bool → ℝ) (c : ℝ)
    (h : ∀ o o', G o o' = if o = o' then c else 0) (π : Equiv.Perm (Fin n × Bool)) (s : Fin n × Bool → Bool) :
    KeepsSigned G π s := by
  intro i j
  rw [h, h]
  by_cases hij : i = j
  · subst hij; cases hs : s i <;> simp [sg]
  · simp [hij, π.injective.ne hij]

/-- **3. K1's table on records is the rings' score.** Records at one cost above nought, each output party to one at
least, the table kept by the holds: no record has two outputs as parties, every output is
party to equally many, and the table read on two numbers is that cost times that number times the score. -/
theorem the_table_on_records_is_the_score_of_the_rings {W : Type*} [Fintype W] (eps : ℝ) (heps : 0 < eps)
    (mark : Fin n × Bool → W → Bool) (own : ∀ o, ∃ a, mark o a = true)
    (hH : HoldsKeep (atomTable (fun _ : W => eps) mark)) :
    ∃ k : ℕ, 1 ≤ k ∧ (∀ a o o', o ≠ o' → mark o a = true → mark o' a = true → False) ∧
      (∀ o, (Finset.univ.filter fun a => mark o a = true).card = k) ∧
      ∀ e p : Fin n → ℂ, recordForm (fun _ : W => eps) mark e p = eps * k * score e p := by
  rcases isEmpty_or_nonempty (Fin n × Bool) with hn | ⟨⟨o₀⟩⟩
  · refine ⟨1, le_rfl, fun _ o => (hn.false o).elim, fun o => (hn.false o).elim, ?_⟩
    exact (at_one_cost_the_record_form_is_k_times_the_cost_times_the_score_exactly_when_no_record_has_two_outputs_and_each_has_k
      _ eps heps (fun _ => rfl) mark 1).2 ⟨fun _ o => (hn.false o).elim, fun o => (hn.false o).elim⟩
  · have hT := where_the_holds_keep_it_the_table_is_one_number_on_the_diagonal_and_nought_off_it
      _ (K1s_table_is_the_same_in_either_order (fun _ : W => eps) mark) hH o₀
    have cnt : ∀ o, atomTable (fun _ : W => eps) mark o o =
        eps * ((Finset.univ.filter fun a => mark o a = true).card : ℝ) := fun o => by
      rw [with_every_record_at_one_cost_two_outputs_score_that_cost_times_the_number_of_records_both_are_party_to
        _ eps (fun _ => rfl) mark o o]
      simp only [and_self]
    obtain ⟨k, hk⟩ : ∃ k, k = (Finset.univ.filter fun a => mark o₀ a = true).card := ⟨_, rfl⟩
    have hc : ∀ o o', atomTable (fun _ : W => eps) mark o o' = if o = o' then eps * k else 0 := by
      intro o o'; rw [hT, cnt o₀, hk]
    have form := (the_record_form_is_c_times_the_score_exactly_when_K1s_table_is_c_on_the_diagonal_and_nought_off_it
      _ mark (eps * k)).2 hc
    have both := (at_one_cost_the_record_form_is_k_times_the_cost_times_the_score_exactly_when_no_record_has_two_outputs_and_each_has_k
      _ eps heps (fun _ => rfl) mark k).1 form
    refine ⟨k, ?_, both.1, both.2, form⟩
    obtain ⟨a, ha⟩ := own o₀
    rw [hk]
    exact Finset.card_pos.2 ⟨a, by simp [ha]⟩

/-- **4. The boundary-role map is not a choice.** A linear exchange that carries each run's class as a preparation to
the same run's class as a test is the identity, since the runs' classes span. -/
theorem the_boundary_role_exchange_is_the_identity (r : Fin n) (θ : (Fin n → ℂ) ≃ₗ[ℝ] (Fin n → ℂ))
    (h : ∀ w, θ (runClass r w) = runClass r w) : θ = LinearEquiv.refl ℝ (Fin n → ℂ) := by
  apply LinearEquiv.toLinearMap_injective
  refine LinearMap.ext_on_range (the_classes_runs_make_from_one_ring_span r) fun w => ?_
  simpa using h w

/-- K1's three hypotheses for a positive multiple of the score. -/
theorem a_positive_multiple_of_the_score_meets_K1 (F : (Fin n → ℂ) → (Fin n → ℂ) → ℝ) (c : ℝ) (hc : 0 < c)
    (h : ∀ e p, F e p = c * score e p) :
    IsBilinear F ∧ IsNondegenerate F ∧ FaithfulNonnegDiagonal F (LinearEquiv.refl ℝ (Fin n → ℂ)) ∧
      ∀ r, Linearizes (fun v w => c * wordScore r v w) (runClass r) (runClass r) F := by
  obtain ⟨b1, b2, b3, b4⟩ := the_score_is_bilinear (n := n)
  obtain ⟨l, r⟩ := the_score_is_nondegenerate (n := n)
  obtain ⟨p, z⟩ := the_diagonal_is_faithful_and_nonnegative (n := n)
  refine ⟨⟨fun e e' p => ?_, fun t e p => ?_, fun e p p' => ?_, fun t e p => ?_⟩, ⟨fun e he => l e fun p => ?_,
    fun q hq => r q fun e => ?_⟩, ⟨fun x => ?_, fun x hx => z x ?_⟩, fun r v w => ?_⟩
  · rw [h, h, h, b1]; ring
  · rw [h, h, b2]; ring
  · rw [h, h, h, b3]; ring
  · rw [h, h, b4]; ring
  · have := he p; rw [h] at this; exact (mul_eq_zero.1 this).resolve_left hc.ne'
  · have := hq e; rw [h] at this; exact (mul_eq_zero.1 this).resolve_left hc.ne'
  · rw [h]; exact mul_nonneg hc.le (p x)
  · rw [h] at hx; exact (mul_eq_zero.1 hx).resolve_left hc.ne'
  · rw [h, the_score_of_a_completed_word_is_the_pairing_of_its_classes r v w]

/-- **5. The space is not supplied.** A real combination of completed words has class nought exactly when every
completed test scores it nought: the numbers on the rings are the words' linearization over its radical. -/
theorem the_numbers_on_the_rings_are_the_words_over_their_radical (r : Fin n) (x : List (RMove n) →₀ ℝ) :
    Finsupp.linearCombination ℝ (runClass r) x = 0 ↔ ∀ v, x.sum (fun w a => a * wordScore r v w) = 0 := by
  have key : ∀ v, score (runClass r v) (Finsupp.linearCombination ℝ (runClass r) x) =
      x.sum fun w a => a * wordScore r v w := by
    intro v
    let f : (Fin n → ℂ) →ₗ[ℝ] ℝ :=
      { toFun := score (runClass r v)
        map_add' := (the_score_is_bilinear (n := n)).2.2.1 _
        map_smul' := fun t p => (the_score_is_bilinear (n := n)).2.2.2 t _ p }
    change f _ = _
    rw [Finsupp.linearCombination_apply, map_finsuppSum]
    refine Finsupp.sum_congr fun w _ => ?_
    rw [map_smul, smul_eq_mul]
    exact congrArg (x w * ·) (the_score_of_a_completed_word_is_the_pairing_of_its_classes r v w)
  constructor
  · intro h v; rw [← key, h]
    simpa using (the_score_is_bilinear (n := n)).2.2.2 0 (runClass r v) 0
  · intro h
    refine (the_score_is_nondegenerate (n := n)).2 _ fun e => ?_
    have he : e ∈ Submodule.span ℝ (Set.range (runClass r)) := by
      rw [the_classes_runs_make_from_one_ring_span]; trivial
    obtain ⟨b1, b2, _, _⟩ := the_score_is_bilinear (n := n)
    induction he using Submodule.span_induction with
    | mem y hy => obtain ⟨v, rfl⟩ := hy; rw [key]; exact h v
    | zero => simpa using b2 0 0 _
    | add a b _ _ ha hb => rw [b1, ha, hb, add_zero]
    | smul t a _ ha => rw [b2, ha, mul_zero]

/-! ### The records: each output one distinction with one record (B06), its record kept when it is drawn (record 112) -/

section Records

open APFPaper1.Source

variable {Dn Pr R : Type*} [DecidableEq Dn] {M : Pr → Set R} {A : Pr → Set R → Dn → Prop}
  {V : Pr → Dn → Set R → Prop} {test : Dn → Prop}

omit [DecidableEq Dn] in
/-- **6. An output's own record.** One record each, and some process that draws nothing: each tested output needs a
record, when it alone is drawn, that nothing drawn does not need. No process that draws two outputs is asked for. -/
theorem each_output_needs_a_record_of_its_own (one : OneRecordEach M A V) {q₀ : Pr}
    (none : DrawsExactly M A V test q₀ ∅) (d : Dn) (hd : test d) :
    ∃ a, a ∈ sourceNeeds M A V {d} ∧ a ∉ sourceNeeds M A V ∅ := by
  obtain ⟨own, law⟩ := one
  have bad : ¬ own d ⊆ M q₀ := fun sub => absurd (none.2 d hd ((law q₀ d).2 sub)) (Finset.notMem_empty d)
  obtain ⟨a, ha, hn⟩ := Set.not_subset.mp bad
  exact ⟨a, fun p hp => (law p d).1 (hp d (Finset.mem_singleton_self d)) ha, fun h => hn (h q₀ none.1)⟩

/-- **7. K1 on held rings, from the records.** One record each; some process draws nothing; the outputs of `n` held
rings are tested, and the records each needs alone are among a finite set `K`, at one cost above nought. Where the
holds keep K1's table on `K` (ruling B, as typed), that table read on two numbers is a positive multiple of the
occupant's score, and meets K1's typed hypotheses; the score of completed words is its pairing. -/
theorem K1_on_held_rings_from_the_records (one : OneRecordEach M A V) {q₀ : Pr}
    (none : DrawsExactly M A V test q₀ ∅) (out : Fin n × Bool → Dn) (hd : ∀ o, test (out o)) (K : Finset R)
    (hK : ∀ o, sourceNeeds M A V {out o} ⊆ ↑K) (eps : ℝ) (heps : 0 < eps)
    (hH : HoldsKeep (partyScore (fun _ : ↥K => eps) (outKeeps M A V out K))) :
    ∃ k : ℕ, 1 ≤ k ∧
      let F := recordForm (fun _ : ↥K => eps) (partyMark (outKeeps M A V out K))
      (∀ e p : Fin n → ℂ, F e p = eps * k * score e p) ∧ IsBilinear F ∧ IsNondegenerate F ∧
        FaithfulNonnegDiagonal F (LinearEquiv.refl ℝ (Fin n → ℂ)) ∧
        ∀ r, Linearizes (fun v w => eps * k * wordScore r v w) (runClass r) (runClass r) F := by
  have own : ∀ o, ∃ a, partyMark (outKeeps M A V out K) o a = true := fun o => by
    obtain ⟨a, h1, h0⟩ := each_output_needs_a_record_of_its_own one none (out o) (hd o)
    refine ⟨⟨a, hK o h1⟩, ?_⟩
    unfold partyMark
    rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
    refine ⟨∅, ?_, ?_⟩
    · unfold outKeeps sourceKeeps
      rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
      simpa using h1
    · unfold outKeeps sourceKeeps
      rw [@decide_eq_false_iff_not _ (Classical.propDecidable _)]
      simpa using h0
  obtain ⟨k, hk, _, _, form⟩ := the_table_on_records_is_the_score_of_the_rings eps heps _ own hH
  have hpos : 0 < eps * (k : ℝ) := mul_pos heps (by exact_mod_cast hk)
  exact ⟨k, hk, form, a_positive_multiple_of_the_score_meets_K1 _ _ hpos form⟩

/-- **8. The same, each output drawn alone.** The table on the records each output needs when it alone is drawn. -/
theorem K1_on_held_rings_from_the_records_each_output_needs_alone (one : OneRecordEach M A V) {q₀ : Pr}
    (none : DrawsExactly M A V test q₀ ∅) (out : Fin n × Bool → Dn) (hd : ∀ o, test (out o)) (K : Finset R)
    (hK : ∀ o, sourceNeeds M A V {out o} ⊆ ↑K) (eps : ℝ) (heps : 0 < eps)
    (hH : HoldsKeep (atomTable (fun _ : ↥K => eps) (aloneMark M A V out K))) :
    ∃ k : ℕ, 1 ≤ k ∧
      let F := recordForm (fun _ : ↥K => eps) (aloneMark M A V out K)
      (∀ e p : Fin n → ℂ, F e p = eps * k * score e p) ∧ IsBilinear F ∧ IsNondegenerate F ∧
        FaithfulNonnegDiagonal F (LinearEquiv.refl ℝ (Fin n → ℂ)) ∧
        ∀ r, Linearizes (fun v w => eps * k * wordScore r v w) (runClass r) (runClass r) F := by
  have own : ∀ o, ∃ a, aloneMark M A V out K o a = true := fun o => by
    obtain ⟨a, h1, _⟩ := each_output_needs_a_record_of_its_own one none (out o) (hd o)
    refine ⟨⟨a, hK o h1⟩, ?_⟩
    unfold aloneMark outKeeps sourceKeeps
    rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
    simpa using h1
  obtain ⟨k, hk, _, _, form⟩ := the_table_on_records_is_the_score_of_the_rings eps heps _ own hH
  have hpos : 0 < eps * (k : ℝ) := mul_pos heps (by exact_mod_cast hk)
  exact ⟨k, hk, form, a_positive_multiple_of_the_score_meets_K1 _ _ hpos form⟩

/-- **9. Where the holds keep ruling B's table, the two tables are one:** no record is joint to two outputs, and an
output is party to exactly the records it needs alone. -/
theorem where_the_holds_keep_ruling_Bs_table_an_output_is_party_to_what_it_needs_alone
    (used : EveryRecordIsDrawn M A V test) {q₀ : Pr} (none : DrawsExactly M A V test q₀ ∅)
    (out : Fin n × Bool → Dn) (K : Finset R)
    (apart : ∀ (a : ↥K) o o', o ≠ o' → partyMark (outKeeps M A V out K) o a = true →
      partyMark (outKeeps M A V out K) o' a = true → False) (o : Fin n × Bool) (a : ↥K) :
    partyMark (outKeeps M A V out K) o a = true ↔ aloneMark M A V out K o a = true := by
  have kp : ∀ T, outKeeps M A V out K T a = true ↔ a.val ∈ sourceNeeds M A V (T.image out) := fun T => by
    unfold outKeeps sourceKeeps
    exact @decide_eq_true_iff _ (Classical.propDecidable _)
  have pm : ∀ q, partyMark (outKeeps M A V out K) q a = true ↔ PartyTo (outKeeps M A V out K) q a := fun q => by
    unfold partyMark
    exact @decide_eq_true_iff _ (Classical.propDecidable _)
  have h0 : outKeeps M A V out K ∅ a = false := by
    rw [← Bool.not_eq_true, kp]
    intro h
    obtain ⟨S, hS, ht, hs, _⟩ := used q₀ a.val (h q₀ (by simpa using none.1))
    obtain ⟨d, hd⟩ := hS
    exact absurd (none.2 d (ht d hd) (hs d hd)) (Finset.notMem_empty d)
  have mono' : ∀ S T, S ⊆ T → outKeeps M A V out K S a = true → outKeeps M A V out K T a = true := fun S T h hS => by
    rw [kp] at hS ⊢
    exact fun p hp => hS p fun d hd => hp d (Finset.image_subset_image h hd)
  have single : ∀ T, outKeeps M A V out K T a = true → ∃ q ∈ T, outKeeps M A V out K {q} a = true := by
    intro T
    induction T using Finset.strongInduction with
    | H T ih =>
      intro hT
      by_cases hex : ∃ q ∈ T, outKeeps M A V out K (T.erase q) a = true
      · obtain ⟨q, hq, hk⟩ := hex
        obtain ⟨q', hq', hk'⟩ := ih _ (Finset.erase_ssubset hq) hk
        exact ⟨q', Finset.mem_of_mem_erase hq', hk'⟩
      · push Not at hex
        have party : ∀ q ∈ T, partyMark (outKeeps M A V out K) q a = true := fun q hq => by
          rw [pm]
          exact ⟨T.erase q, by rwa [Finset.insert_erase hq], by simpa using hex q hq⟩
        have hne : T.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; rintro rfl; rw [h0] at hT; cases hT
        obtain ⟨q, hq⟩ := hne
        refine ⟨q, hq, ?_⟩
        have : T = {q} := by
          refine Finset.eq_singleton_iff_unique_mem.2 ⟨hq, fun q' hq' => ?_⟩
          by_contra hne'
          exact apart a q' q hne' (party q' hq') (party q hq)
        rwa [← this]
  rw [pm]
  constructor
  · rintro ⟨S, h1, h2⟩
    obtain ⟨q, hq, hk⟩ := single _ h1
    rcases Finset.mem_insert.1 hq with rfl | hqS
    · exact hk
    · rw [mono' {q} S (Finset.singleton_subset_iff.2 hqS) hk] at h2; cases h2
  · intro h
    exact ⟨∅, by simpa [aloneMark] using h, h0⟩

end Records

/-! ### A model, and a control -/

/-- **10. The premises can all be met together,** for any number of rings: each process draws a set of outputs and
keeps one record for each. The table is then `eps` on the diagonal and nought off it. -/
theorem the_premises_are_met_together (n : ℕ) (eps : ℝ) :
    let M : Finset (Fin n × Bool) → Set (Fin n × Bool) := fun p => ↑p
    let A : Finset (Fin n × Bool) → Set (Fin n × Bool) → Fin n × Bool → Prop := fun _ σ d => d ∈ σ
    let V : Finset (Fin n × Bool) → Fin n × Bool → Set (Fin n × Bool) → Prop := fun _ _ _ => True
    APFPaper1.Source.OneRecordEach M A V ∧ APFPaper1.Source.EveryRecordIsDrawn M A V (fun _ => True) ∧
      APFPaper1.Source.DrawsExactly M A V (fun _ => True) ∅ ∅ ∧
      HoldsKeep (partyScore (fun _ : ↥(Finset.univ : Finset (Fin n × Bool)) => eps)
        (outKeeps M A V id Finset.univ)) := by
  intro M A V
  have needs : ∀ T : Finset (Fin n × Bool), sourceNeeds M A V T = ↑T := fun T => by
    ext a
    constructor
    · intro h; exact h T fun d hd => ⟨{d}, by simpa [M] using hd, rfl, trivial⟩
    · intro h p hp
      obtain ⟨σ, hσ, hd, _⟩ := hp a h
      exact hσ hd
  refine ⟨⟨fun d => {d}, fun p d => ?_⟩, fun p r hr => ?_, ⟨by simp [SourceServes], ?_⟩, ?_⟩
  · constructor
    · rintro ⟨σ, hσ, hd, _⟩; simpa using hσ hd
    · intro h; exact ⟨{d}, h, rfl, trivial⟩
  · refine ⟨{r}, Finset.singleton_nonempty r, fun _ _ => trivial, fun d hd => ?_, ?_⟩
    · rw [Finset.mem_singleton.1 hd]; exact ⟨{r}, by simpa using hr, rfl, trivial⟩
    · rw [needs]; simp
  · rintro d _ ⟨σ, hσ, hd, _⟩; simpa [M] using hσ hd
  · have hT : ∀ o o', partyScore (fun _ : ↥(Finset.univ : Finset (Fin n × Bool)) => eps)
        (outKeeps M A V id Finset.univ) o o' = if o = o' then eps else 0 := by
      have kp : ∀ T (a : ↥(Finset.univ : Finset (Fin n × Bool))),
          outKeeps M A V id Finset.univ T a = true ↔ a.val ∈ T := fun T a => by
        unfold outKeeps sourceKeeps
        rw [@decide_eq_true_iff _ (Classical.propDecidable _), needs]; simp
      have hm : ∀ o a, partyMark (outKeeps M A V id Finset.univ) o a = true ↔ a = ⟨o, Finset.mem_univ o⟩ := by
        intro o a
        unfold partyMark
        rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
        constructor
        · rintro ⟨S, h1, h2⟩
          rw [← Bool.not_eq_true, kp] at h2
          rw [kp] at h1
          exact Subtype.ext ((Finset.mem_insert.1 h1).resolve_right h2)
        · rintro rfl
          exact ⟨∅, by rw [kp]; simp, by rw [← Bool.not_eq_true, kp]; simp⟩
      intro o o'
      rw [partyScore, K1s_table_of_own_records_is_each_records_cost_on_the_diagonal_and_nought_off_it _ _
        (fun o => ⟨o, Finset.mem_univ o⟩) (fun a b h => congrArg Subtype.val h) hm o o']
    exact ⟨fun r => such_a_table_is_kept_by_every_rearrangement _ eps hT _ _,
      fun j k _ => such_a_table_is_kept_by_every_rearrangement _ eps hT _ _⟩

/-- **11. Control.** Where a record at a cost above nought has two outputs as parties, some hold does not keep the
table: the premise on holds does the work, and is not met by every table. -/
theorem where_a_record_is_shared_some_hold_does_not_keep_the_table {W : Type*} [Fintype W] (eps : ℝ) (heps : 0 < eps)
    (mark : Fin n × Bool → W → Bool) (a : W) (o o' : Fin n × Bool) (hne : o ≠ o') (h : mark o a = true)
    (h' : mark o' a = true) : ¬ HoldsKeep (atomTable (fun _ : W => eps) mark) := by
  intro hH
  have h0 := where_the_holds_keep_it_the_table_is_one_number_on_the_diagonal_and_nought_off_it _
    (K1s_table_is_the_same_in_either_order (fun _ : W => eps) mark) hH o o o'
  rw [if_neg hne, an_entry_of_K1s_table_is_nought_exactly_when_no_costly_record_has_both_as_parties _
    (fun _ => heps.le)] at h0
  exact h0 a heps h h'

/-! ### The outputs read against one more ring of the same context

Record 153: the common knock is seen by no record. Two common knocks turn every output over, so no output of a held
ring, taken by itself, is something a record keeps. Read against one more held ring of the same context, it is. -/

section Reference

/-- **12. No output by itself is seen by a record that does not see the common knock:** two common knocks turn it over. -/
theorem two_common_knocks_turn_every_output_over (o : Outs n) (p : Fin n × Bool) : cknock (cknock o) p = !o p := by
  obtain ⟨r, x⟩ := p; cases x <;> simp [cknock]

/-- **13. Read against one more ring, every output is unseen by the common knock,** and it is the phase of its ring over
the phase of that ring. With that ring at its first state the reading is the outputs themselves. -/
theorem read_against_one_more_ring_the_common_knock_changes_nothing (o : Outs (n + 1)) :
    readAgainst (cknock o) = readAgainst o ∧
      (∀ r, phases (readAgainst o) r = phases o r.succ * star (phases o 0)) ∧
      (o (0, false) = false → o (0, true) = false → ∀ p : Fin n × Bool, readAgainst o p = o (p.1.succ, p.2)) := by
  refine ⟨?_, fun r => ?_, fun h0 h1 p => ?_⟩
  · funext p; obtain ⟨r, x⟩ := p
    cases h0 : o (0, false) <;> cases h1 : o (0, true) <;> cases x <;> simp [readAgainst, cknock, h0, h1, against]
  · cases h0 : o (0, false) <;> cases h1 : o (0, true) <;> cases h2 : o (r.succ, false) <;>
      cases h3 : o (r.succ, true) <;> simp [phases, readAgainst, against, ph, h0, h1, h2, h3]
  · obtain ⟨r, x⟩ := p; cases x <;> simp [readAgainst, against, h0, h1]

/-- **14. The holds act on the outputs so read as they act on outputs:** the knock on one of the `n` rings, and the
heading turn of two of them, that ring left alone. -/
theorem the_holds_act_on_the_outputs_read_against_one_more_ring (o : Outs (n + 1)) (r j k : Fin n) :
    readAgainst (rearr (knockPerm r.succ) (knockSign r.succ) o) =
        rearr (knockPerm r) (knockSign r) (readAgainst o) ∧
      readAgainst (rearr (turnPerm j.succ k.succ) (turnSign j.succ) o) =
        rearr (turnPerm j k) (turnSign j) (readAgainst o) := by
  have z : ∀ m : Fin n, (0 : Fin (n + 1)) ≠ m.succ := fun m => (Fin.succ_ne_zero m).symm
  constructor
  · funext p; obtain ⟨a, x⟩ := p
    by_cases ha : a = r
    · subst ha
      cases h0 : o (0, false) <;> cases h1 : o (0, true) <;> cases x <;>
        simp [readAgainst, rearr, knockPerm, knockSign, against, h0, h1, z a]
    · have ha' : a.succ ≠ r.succ := fun h => ha (Fin.succ_injective _ h)
      cases x <;> simp [readAgainst, rearr, knockPerm, knockSign, ha, z r]
  · have hs : ∀ a : Fin n, Equiv.swap j.succ k.succ a.succ = (Equiv.swap j k a).succ := fun a =>
      ((Fin.succ_injective n).swap_apply j k a)
    have h0 : Equiv.swap j.succ k.succ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (z j) (z k)
    funext p; obtain ⟨a, x⟩ := p
    by_cases ha : a = j
    · subst ha
      cases h2 : o (0, false) <;> cases h3 : o (0, true) <;> cases x <;>
        simp [readAgainst, rearr, turnPerm, turnSign, against, h0, h2, h3, z a, hs a]
    · have ha' : a.succ ≠ j.succ := fun h => ha (Fin.succ_injective _ h)
      cases x <;> simp [readAgainst, rearr, turnPerm, turnSign, ha, h0, z j, hs a]

/-- **15. So K1's classes are told apart where a common phase is not seen.** Two matrices on the `n` rings, one more ring
left alone, are one up to a number exactly when they are one. -/
theorem beside_a_ring_left_alone_one_up_to_a_number_is_one (A B : Matrix (Fin n) (Fin n) ℂ) :
    (∃ c : ℂ, fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 A = c • fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 B) ↔ A = B := by
  constructor
  · rintro ⟨c, h⟩
    have h1 := congrFun (congrFun h (Sum.inl ())) (Sum.inl ())
    simp at h1
    ext a b
    have h2 := congrFun (congrFun h (Sum.inr a)) (Sum.inr b)
    simpa [← h1] using h2
  · rintro rfl; exact ⟨1, by simp⟩

end Reference

/-- **16. Control, on ruling B's table as typed.** Where no process draws two outputs `o`, `o'` together, the family of
the two needs every record, vacuously: `o` is then party, as typed, to another output's record, and some hold does not
keep that table. The table on the records each output needs alone does not meet this. -/
theorem where_two_outputs_are_never_drawn_together_the_typed_table_is_not_kept {Dn Pr R : Type*} [DecidableEq Dn]
    (M : Pr → Set R) (A : Pr → Set R → Dn → Prop) (V : Pr → Dn → Set R → Prop) (out : Fin n × Bool → Dn)
    (K : Finset R) (eps : ℝ) (heps : 0 < eps) (o o' o'' : Fin n × Bool) (hne : o ≠ o'')
    (never : ∀ p, ¬ SourceServes M A V p {out o, out o'}) (a : ↥K) (h1 : a.val ∈ sourceNeeds M A V {out o''})
    (h2 : a.val ∉ sourceNeeds M A V {out o'}) (h3 : a.val ∉ sourceNeeds M A V ∅) :
    ¬ HoldsKeep (partyScore (fun _ : ↥K => eps) (outKeeps M A V out K)) := by
  have kp : ∀ T, outKeeps M A V out K T a = true ↔ a.val ∈ sourceNeeds M A V (T.image out) := fun T => by
    unfold outKeeps sourceKeeps
    exact @decide_eq_true_iff _ (Classical.propDecidable _)
  have pm : ∀ q, partyMark (outKeeps M A V out K) q a = true ↔ PartyTo (outKeeps M A V out K) q a := fun q => by
    unfold partyMark
    exact @decide_eq_true_iff _ (Classical.propDecidable _)
  refine where_a_record_is_shared_some_hold_does_not_keep_the_table eps heps _ a o o'' hne ?_ ?_
  · rw [pm]
    refine ⟨{o'}, ?_, ?_⟩
    · rw [kp]; intro p hp; exact absurd (by simpa [Finset.image_insert] using hp) (never p)
    · rw [← Bool.not_eq_true, kp]; simpa using h2
  · rw [pm]
    refine ⟨∅, ?_, ?_⟩
    · rw [kp]; simpa using h1
    · rw [← Bool.not_eq_true, kp]; simpa using h3

/-- **17. A model with one output drawn at a time.** Each process draws one output and keeps its record, or draws
nothing. No process draws two outputs; one record each and the process that draws nothing hold; and the table on the
records each output needs alone is kept by the holds. -/
theorem the_premises_are_met_with_one_output_drawn_at_a_time (n : ℕ) (eps : ℝ) :
    let M : Option (Fin n × Bool) → Set (Fin n × Bool) := fun p => {d | p = some d}
    let A : Option (Fin n × Bool) → Set (Fin n × Bool) → Fin n × Bool → Prop := fun _ σ d => d ∈ σ
    let V : Option (Fin n × Bool) → Fin n × Bool → Set (Fin n × Bool) → Prop := fun _ _ _ => True
    APFPaper1.Source.OneRecordEach M A V ∧ APFPaper1.Source.EveryRecordIsDrawn M A V (fun _ => True) ∧
      APFPaper1.Source.DrawsExactly M A V (fun _ => True) none ∅ ∧
      (∀ o o', o ≠ o' → ∀ p, ¬ SourceServes M A V p {o, o'}) ∧
      HoldsKeep (atomTable (fun _ : ↥(Finset.univ : Finset (Fin n × Bool)) => eps)
        (aloneMark M A V id Finset.univ)) := by
  intro M A V
  have needs : ∀ o : Fin n × Bool, sourceNeeds M A V {o} = {o} := fun o => by
    ext a
    constructor
    · intro h
      have : some o = some a := h (some o) fun d hd =>
        ⟨{d}, by rw [Finset.mem_singleton.1 hd]; simp [M], rfl, trivial⟩
      exact (Option.some.inj this).symm
    · rintro rfl p hp
      obtain ⟨σ, hσ, hd, _⟩ := hp a (Finset.mem_singleton_self a)
      exact hσ hd
  refine ⟨⟨fun d => {d}, fun p d => ?_⟩, fun p r hr => ?_, ⟨by simp [SourceServes], ?_⟩, ?_, ?_⟩
  · constructor
    · rintro ⟨σ, hσ, hd, _⟩; simpa using hσ hd
    · intro h; exact ⟨{d}, h, rfl, trivial⟩
  · refine ⟨{r}, Finset.singleton_nonempty r, fun _ _ => trivial, fun d hd => ?_, by rw [needs]; rfl⟩
    rw [Finset.mem_singleton.1 hd]; exact ⟨{r}, by simpa using hr, rfl, trivial⟩
  · rintro d _ ⟨σ, hσ, hd, _⟩; exact absurd (hσ hd) (by simp [M])
  · intro o o' hne p hp
    obtain ⟨σ, h1, h2, _⟩ := hp o (by simp)
    obtain ⟨τ, h3, h4, _⟩ := hp o' (by simp)
    have e1 : p = some o := h1 h2
    have e2 : p = some o' := h3 h4
    exact hne (Option.some.inj (e1.symm.trans e2))
  · have hm : ∀ o a, aloneMark M A V id Finset.univ o a = true ↔ a = ⟨o, Finset.mem_univ o⟩ := by
      intro o a
      unfold aloneMark outKeeps sourceKeeps
      rw [@decide_eq_true_iff _ (Classical.propDecidable _), Finset.image_singleton, id, needs]
      exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩
    have hT : ∀ o o', atomTable (fun _ : ↥(Finset.univ : Finset (Fin n × Bool)) => eps)
        (aloneMark M A V id Finset.univ) o o' = if o = o' then eps else 0 := fun o o' =>
      K1s_table_of_own_records_is_each_records_cost_on_the_diagonal_and_nought_off_it _ _
        (fun o => ⟨o, Finset.mem_univ o⟩) (fun a b h => congrArg Subtype.val h) hm o o'
    exact ⟨fun r => such_a_table_is_kept_by_every_rearrangement _ eps hT _ _,
      fun j k _ => such_a_table_is_kept_by_every_rearrangement _ eps hT _ _⟩

/-! ### From B06's proposed form, in any context -/

section Form

open APFPaper1.Continuation APFPaper1.Source APFB06

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
  [∀ g, DecidableEq (Record g)]

/-- **18. K1 on held rings, from B06's proposed form.** In any context `g`, let the outputs of `n` held rings be tested
distinctions of `g`, each drawn by some process. There is a finite set `K` of kept records, each a record of a process
that draws one of the outputs, holding every record an output needs alone. If the holds keep K1's table on `K`, on the records
each output needs alone or as ruling B is typed, that table read on two numbers is `epsilon g` times a whole number `k` of at least one times the occupant's score; it is
bilinear and nondegenerate, its diagonal is nonnegative and nought only at nought, and the score of completed words is
its pairing. Every exchange of the two boundary roles that carries each run's class as a preparation to its class as a
test is the identity. -/
theorem K1_on_held_rings_from_B06s_proposed_form
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g) (calibration : (g : Context) → R g → NNReal)
    (C : Context → NNReal) (D : (g : Context) → Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
    (protocols : (g : Context) → Set (WordFrom Frag g))
    (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) → Set {p // p ∈ protocols g})
    (actualJoint : Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
      Task (Cont step resource calibration C g) (D g) → Prop)
    (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
      Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)
    (tested : (g : Context) → Task (Cont step resource calibration C g) (D g) → Prop) (epsilon : Context → ℝ)
    (hB06 : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J actualJoint keptFrag
      sufficient usesToRealize tested epsilon)
    (g : Context) [DecidableEq (Task (Cont step resource calibration C g) (D g))]
    (out : Fin n × Bool → Task (Cont step resource calibration C g) (D g)) (hd : ∀ o, tested g (out o))
    (drawn : ∀ o, ∃ q : {p // p ∈ protocols g}, SourceServes
      (fun q : {p // p ∈ protocols g} => (↑(keptByFragments keptFrag g q.val.2) : Set (Record g)))
      (sufficient g) (usesToRealize g) q {out o}) :
    let M : {p // p ∈ protocols g} → Set (Record g) := fun q => ↑(keptByFragments keptFrag g q.val.2)
    ∃ K : Finset (Record g), (∀ o, sourceNeeds M (sufficient g) (usesToRealize g) {out o} ⊆ ↑K) ∧
      (∀ a ∈ K, ∃ o q, SourceServes M (sufficient g) (usesToRealize g) q {out o} ∧ a ∈ M q) ∧
      ∀ mark : Fin n × Bool → ↥K → Bool, (mark = aloneMark M (sufficient g) (usesToRealize g) out K ∨
          mark = partyMark (outKeeps M (sufficient g) (usesToRealize g) out K)) →
        HoldsKeep (atomTable (fun _ : ↥K => epsilon g) mark) →
        ∃ k : ℕ, 1 ≤ k ∧
          let F := recordForm (fun _ : ↥K => epsilon g) mark
          (∀ e p : Fin n → ℂ, F e p = epsilon g * k * score e p) ∧ IsBilinear F ∧ IsNondegenerate F ∧
            FaithfulNonnegDiagonal F (LinearEquiv.refl ℝ (Fin n → ℂ)) ∧
            (∀ r, Linearizes (fun v w => epsilon g * k * wordScore r v w) (runClass r) (runClass r) F) ∧
            ∀ (r : Fin n) (θ : (Fin n → ℂ) ≃ₗ[ℝ] (Fin n → ℂ)), (∀ w, θ (runClass r w) = runClass r w) →
              θ = LinearEquiv.refl ℝ (Fin n → ℂ) := by
  intro M
  classical
  obtain ⟨_, hrec, _⟩ := hB06
  obtain ⟨one, _, hpos, _, q₀, none⟩ := hrec g
  choose q hq using drawn
  refine ⟨Finset.univ.biUnion fun o => keptByFragments keptFrag g (q o).val.2, fun o a ha => ?_, fun a ha => ?_,
    fun mark hm hH => ?_⟩
  · exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨o, Finset.mem_univ o, ha (q o) (hq o)⟩)
  · obtain ⟨o, _, h⟩ := Finset.mem_biUnion.1 ha
    exact ⟨o, q o, hq o, h⟩
  · have hK : ∀ o, sourceNeeds M (sufficient g) (usesToRealize g) {out o} ⊆
        ↑(Finset.univ.biUnion fun o => keptByFragments keptFrag g (q o).val.2) := fun o a ha =>
      Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨o, Finset.mem_univ o, ha (q o) (hq o)⟩)
    rcases hm with rfl | rfl
    · obtain ⟨k, hk, form, h1, h2, h3, h4⟩ :=
        K1_on_held_rings_from_the_records_each_output_needs_alone one none out hd _ hK (epsilon g) hpos hH
      exact ⟨k, hk, form, h1, h2, h3, h4, fun r θ h => the_boundary_role_exchange_is_the_identity r θ h⟩
    · obtain ⟨k, hk, form, h1, h2, h3, h4⟩ :=
        K1_on_held_rings_from_the_records one none out hd _ hK (epsilon g) hpos hH
      exact ⟨k, hk, form, h1, h2, h3, h4, fun r θ h => the_boundary_role_exchange_is_the_identity r θ h⟩

end Form

end APFBuilder.K1OnHeldRings
