/-
name: APFSib_A_record_tells_the_drawn_example_from_the_sixteen_and_records_kept_at_the_members_pass_to_pairs
title: A record tells the drawn example from the sixteen and records kept at the members pass to pairs
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 The example stays in the class after every set of records, by completed holds. This is not the page's own rule, which looks at each line. The sixteen do less once a ring is recorded, on states of one density too. The witness for that is Auditor 336's.
 Proved here: the_drawn_example_stays, of_the_sixteen, own_of_the_sixteen, only_half_way_round, a_record_tells_them_apart, only_real_numbers, it_does_less_on_states_of_one_density, records_kept_at_the_members.
note: Sib 701, passed by Auditor 337. The strict rule of record 271 is laid on completed holds. It is not derived. The recorded values are supplied: nothing here shows that anything is registered, or which outcome. This explains one use of the count in record 193 and does not derive it. A companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world: record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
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

open APFSib.StandsFor (sixteen told told_does stepU stepZ matU matZ)

/-- **The drawn example stays in the class** after every set of records, under the strict rule -/
theorem the_drawn_example_stays (n : ℕ) (K : Finset (Rd n)) (k : ℕ) (e : Fin k ≃ {r : Fin n // Open K r}) (x₀ : (DrawnOccupant.onTheData n).X) :
    InClass (afterRecords (DrawnOccupant.onTheData n) K e x₀) :=
  in_the_class_after_every_record_exactly_when_it_has_every_hold.2 (fun w => own_of (APFSib.StandsFor.every_run_is_the_examples_own w)) K k e x₀

/-- what every run of the sixteen has: the two rings are turned by the same up to a half, when they stay where they are -/
theorem of_the_sixteen (u : List Bool) : (ract (told u) 0 0) ^ 2 = (ract (told u) 1 1) ^ 2 ∧ (ract (told u) 0 1) ^ 2 = -(ract (told u) 1 0) ^ 2 ∧
    ract (told u) 0 0 * ract (told u) 0 1 = 0 ∧ ract (told u) 1 1 * ract (told u) 1 0 = 0 ∧ ract (told u) 0 0 * ract (told u) 1 0 = 0 ∧ ract (told u) 1 1 * ract (told u) 0 1 = 0 := by
  induction u with
  | nil => simp [told, ract]
  | cons b u ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    rw [told, ract_app]
    cases b
    · rw [show ract (if false = true then stepU else stepZ) = ract stepZ from rfl, matZ]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      simp
      exact ⟨h1, h2, by simpa using h3, by simpa using h4, by simpa using h5, by simpa using h6⟩
    · rw [show ract (if true = true then stepU else stepZ) = ract stepU from rfl, matU]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      simp
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [h2, mul_pow, Complex.I_sq]; ring
      · rw [mul_pow, Complex.I_sq, h1]; ring
      · simpa [mul_eq_zero, or_comm] using h3
      · simpa [mul_eq_zero, or_comm] using h4
      · simpa [mul_eq_zero, or_comm] using h6
      · simpa [mul_eq_zero, or_comm] using h5

theorem own_of_the_sixteen (u : Own sixteen) : ract u.word = ract (told u.steps) := one_matrix (F := sixteen) fun x => by rw [← u.does]; exact told_does u.steps x

/-- **Record the first ring of the sixteen, and the second can be turned half way round and no other way** -/
theorem only_half_way_round {K : Finset (Rd 2)} (h0 : ¬ Open K 0) {u : Own sixteen} (hu : Leaves u K) : ract u.word 1 1 = 1 ∨ ract u.word 1 1 = -1 := by
  have a := (of_the_sixteen u.steps).1
  rw [← own_of_the_sixteen u, row_of_a_recorded hu h0 0, if_pos rfl, one_pow] at a
  have z : (ract u.word 1 1 - 1) * (ract u.word 1 1 + 1) = 0 := by linear_combination -a
  rcases mul_eq_zero.1 z with h | h
  · exact Or.inl (by linear_combination h)
  · exact Or.inr (by linear_combination h)

/-- **A record tells the two apart.** The sixteen are in the class. Record one ring as marked, and what is left is not. A state that they could test before can no longer be tested -/
theorem a_record_tells_them_apart : InClass sixteen ∧ ∃ (K : Finset (Rd 2)) (e : Fin 1 ≃ {r : Fin 2 // Open K r}) (x₀ : sixteen.X), ¬ InClass (afterRecords sixteen K e x₀) ∧
    ∃ z : (afterRecords sixteen K e x₀).X, Tested sixteen z.1 ∧ ¬ Tested (afterRecords sixteen K e x₀) z := by
  obtain ⟨K, e, o, e0⟩ := alone_left (1 : Fin 2)
  have h0 : ¬ Open K 0 := fun c => zero_ne_one ((o 0).1 c)
  refine ⟨the_sixteen_are_in_it, K, e, (fun _ => true : Outs 2), fun c => ?_, ?_⟩
  · obtain ⟨w, hw, hI⟩ := c.knock
    obtain ⟨u, hu, m⟩ := matrix_of_what_is_left hw
    have r : ract u.word 1 1 = Complex.I := by simpa [onTheRest, e0] using congrFun (congrFun (m.symm.trans hI) 0) 0
    rcases only_half_way_round h0 hu with h | h
    · have := congrArg Complex.re (r.symm.trans h); simp at this
    · have := congrArg Complex.re (r.symm.trans h); simp at this
  · let z : Outs 2 := fun i => if i = (1, true) then false else true
    have hz : ∀ i ∈ K, z i = true := fun i hi => by
      have : i ≠ (1, true) := by rintro rfl; exact (o 1).2 rfl true hi
      simp [z, this]
    obtain ⟨T⟩ := APFSib.StandsFor.sixteen_is_in_the_class.tests
    refine ⟨⟨z, hz⟩, ⟨T.test z, T.marks z⟩, ?_⟩
    rintro ⟨t, ht⟩
    obtain ⟨u, hu, eu⟩ := as_one t.steps
    have a : (afterRecords sixteen K e (fun _ => true : Outs 2)).reads ((afterRecords sixteen K e (fun _ => true : Outs 2)).run t.steps ⟨z, hz⟩) = fun _ => true := ht
    have b := rest_phases (e := e) hu z 0
    have c : phases (sixteen.reads (sixteen.run u.steps z)) (e 0).1 = -1 := by
      rw [← eu ⟨z, hz⟩]
      exact (congrFun (congrArg phases a) 0).trans (phases_all 0)
    have d : phases (sixteen.reads z) 1 = Complex.I := by simp [phases, ph, z, APFSib.StandsFor.sixteen]
    rw [c] at b
    simp only [mulVec, dotProduct, Fin.sum_univ_one, onTheRest, Matrix.submatrix_apply, e0] at b
    rw [d] at b
    rcases only_half_way_round h0 hu with h | h <;> rw [h] at b <;> have := congrArg Complex.re b <;> simp at this

/-- merged runs of the sixteen that leave a record of the first ring as it was have a matrix with real numbers down the middle, and nothing beside them -/
theorem only_real_numbers {K : Finset (Rd 2)} (h0 : ¬ Open K 0) (S : List (Own sixteen)) (hS : ∀ u ∈ S, Leaves u K) :
    runNum (words S) 0 1 = 0 ∧ runNum (words S) 1 0 = 0 ∧ (runNum (words S) 0 0).im = 0 ∧ (runNum (words S) 1 1).im = 0 := by
  induction S with
  | nil => simp [words, runNum]
  | cons u S ih =>
    obtain ⟨a, b, c, d⟩ := ih fun v hv => hS v (List.mem_cons_of_mem _ hv)
    have hu := hS u (by simp)
    have e : runNum (words (u :: S)) = ract u.word + runNum (words S) := by simp [words, runNum]
    have r0 := row_of_a_recorded hu h0
    have c0 := column_of_a_recorded hu h0 (a := 1) one_ne_zero
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e, Matrix.add_apply, a, r0]; simp
    · rw [e, Matrix.add_apply, b, c0, add_zero]
    · rw [e, Matrix.add_apply, Complex.add_im, c, r0]; simp
    · rw [e, Matrix.add_apply, Complex.add_im, d]
      rcases only_half_way_round h0 hu with h | h <;> rw [h] <;> simp

/-- **The sixteen do less once a ring is recorded, in the wider matching too,** on states of one density. The change asked is one quarter turn of the ring that is left, begun from every output
marked. The witness is Auditor 336's -/
theorem it_does_less_on_states_of_one_density {K : Finset (Rd 2)} (h0 : ¬ Open K 0) :
    ¬ ∃ E : List (List (Own sixteen)), (∀ S ∈ E, ∀ u ∈ S, Leaves u K) ∧ ∀ G : State sixteen, densityOf (made E G.1) = D 1 * densityOf G.1 * (D 1)ᴴ := by
  rintro ⟨E, hE, m⟩
  let x : Seen sixteen := ⟨(fun _ => true : Outs 2), all_marked_is_tested rfl⟩
  have xr : x.reads = fun _ => true := rfl
  have num : number [x] = fun _ => -1 := by
    funext i; simp only [number, List.map_cons, List.map_nil, xr, famNum, List.sum_cons, List.sum_nil, add_zero]; exact phases_all i
  let G : State sixteen := ⟨[[x]], [x], by simp, fun c => by rw [num] at c; simpa using congrFun c 0⟩
  have out : outerOf (readsOf G.1) = Matrix.of fun _ _ => 1 := by
    have : outerOf (readsOf G.1) = vecMulVec (number [x]) (star (number [x])) := by simp [outerOf, readsOf, G, number]
    rw [this, num]; ext i j; simp [vecMulVec_apply]
  have im : ∀ E : List (List (Own sixteen)), (∀ S ∈ E, ∀ u ∈ S, Leaves u K) → (outerOf (endsKept (E.map words) (readsOf G.1)) 0 1).im = 0 := fun E => by
    rw [outerOf_ends, out]
    induction E with
    | nil => intro _; simp
    | cons S E ih =>
      intro h
      obtain ⟨a, b, c, d⟩ := only_real_numbers h0 S (h S (by simp))
      rw [List.map_cons, List.map_cons, List.sum_cons, Matrix.add_apply, Complex.add_im, ih fun S' hS' => h S' (List.mem_cons_of_mem _ hS'), add_zero]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, conjTranspose_apply, a, b]
      simp [Complex.mul_im, c, d]
  have l := congrFun (congrFun (m G) 0) 1
  have li : (densityOf (made E G.1) 0 1).im = 0 := by
    rw [densityOf, made_reads, rho, Matrix.smul_apply, smul_eq_mul, ← Complex.ofReal_inv, Complex.im_ofReal_mul, im E hE, mul_zero]
  rw [l, densityOf, rho, out] at li
  simp [Matrix.mul_apply, APFOccupant.RingWords.D, diagonal_apply, Matrix.trace] at li

/-- **Records kept at the members pass to pairs.** Let two contexts each have every hold, and let each keep records of its own outputs. What is left of each is in the class, and so is every
context that has what is left of the two as its members -/
theorem records_kept_at_the_members {m n k k' : ℕ} {A : Context m} {B : Context n} (hA : ∀ w : List (RMove m), Has A (ract w)) (hB : ∀ w : List (RMove n), Has B (ract w)) (hk : 0 < k) (hk' : 0 < k')
    (K : Finset (Rd m)) (e : Fin k ≃ {r : Fin m // Open K r}) (x₀ : A.X) (K' : Finset (Rd n)) (e' : Fin k' ≃ {r : Fin n // Open K' r}) (y₀ : B.X) :
    InClass (afterRecords A K e x₀) ∧ InClass (afterRecords B K' e' y₀) ∧ (∃ C, Both (afterRecords A K e x₀) (afterRecords B K' e' y₀) C) ∧
      ∀ C : Context (k * k'), Both (afterRecords A K e x₀) (afterRecords B K' e' y₀) C → InClass C := by
  have a := in_the_class_after_every_record_exactly_when_it_has_every_hold.2 hA K k e x₀
  have b := in_the_class_after_every_record_exactly_when_it_has_every_hold.2 hB K' k' e' y₀
  exact ⟨a, b, ⟨_, any_two_are_members _ _⟩, fun C c => the_class_is_closed hk hk' c a b⟩

end APFSib.ItsOwnStates
