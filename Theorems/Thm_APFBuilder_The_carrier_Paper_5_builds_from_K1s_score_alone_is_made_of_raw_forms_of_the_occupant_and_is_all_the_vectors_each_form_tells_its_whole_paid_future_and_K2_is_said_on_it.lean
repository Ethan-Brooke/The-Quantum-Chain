/-
name: APFBuilder_The_carrier_Paper_5_builds_from_K1s_score_alone_is_made_of_raw_forms_of_the_occupant_and_is_all_the_vectors_each_form_tells_its_whole_paid_future_and_K2_is_said_on_it
title: The carrier Paper 5 builds from K1s score alone is made of raw forms of the occupant and is all the vectors, each form tells its whole paid future, and K2 is said on it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, K2 with its carrier said (Closet builder/671), 23 December 2026, after Seeker 374 and 375. Research, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 the_carrier_is_the_raw_form, K2_with_its_carrier, Paper_5s_carrier_is_made_of_raw_forms, the_raw_form_is_the_whole_future, no_carrier_is_less, the_shadow, every_vector_is_approached.
note: A family is told by its signed counts, by oriented multiplicity, which stays counted. Nothing is said of a carrier given in some other way, nor of a state with a record kept. Record 165 stays counted until the Auditor and the author say otherwise. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TheRawStatesOfTheOccupantWithTheirFormsAndWhatAFamilyOfThemIsToTheCompletedScores

set_option autoImplicit false

namespace APFBuilder.RawCarrier

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K1FromTheTable APFBuilder.K1Closed APFBuilder.StatesAsForms APFBuilder.AnyRule LawsOfForm Matrix

variable {n : ℕ}

theorem one_form_exactly_when_read_alike (m : Made) (x y : Raw m n) : rawForm m n x = rawForm m n y ↔ rawReading m n x = rawReading m n y := by
  refine (Equivalence.quot_mk_eq_iff (r := OfTheForms.OneForm (ringsOf m n)) ⟨fun _ => AlgebraBy.refl _, fun h => AlgebraBy.symm h, fun h h' => AlgebraBy.trans h h'⟩ x y).trans ⟨fun h => ?_, fun h => ?_⟩
  · have v := LawsOfForm.Proof.sound h
    funext o
    have key : ∀ z : Outs (n + 1), eval (taking {o}) (formOf z) = readAgainst z o := fun z => by
      rw [Bool.eq_iff_iff, the_form_reads]
      refine ⟨fun h => h o (by simp [taking]), fun h p hp => ?_⟩
      have : p = o := by simpa [taking, eq_comm, each_has_its_own_side.eq_iff] using hp
      rw [this]; exact h
    show readAgainst _ o = readAgainst _ o
    rw [← key, ← key]; exact v _
  · refine LawsOfForm.Proof.complete fun ρ => ?_
    have h : readAgainst (ringsOf m n x) = readAgainst (ringsOf m n y) := h
    rw [Bool.eq_iff_iff, the_form_reads, the_form_reads, h]

section

variable [ru : AfterARecord] (m : Made) (eps : NNReal) (C : ℕ → NNReal)

theorem the_common_knock_is_followed_alike (x : StM m n) :
    CtAny m eps C n (m.act n (commonHold (n + 1)) x.1, x.2) = CtAny m eps C n x := by
  rw [AnyRule.what_can_follow_is_read_off_the_outputs, AnyRule.what_can_follow_is_read_off_the_outputs]
  have s : seen m ((m.act n (commonHold (n + 1)) x.1, x.2) : StM m n) = (cknock (seen m x).1, (seen m x).2) :=
    Prod.ext ((m.acts _ _ _).trans (the_common_hold_is_the_common_knock _ _)) rfl
  rw [s]
  funext w
  refine propext ⟨?_, ?_⟩
  · rintro ⟨⟨y, hy⟩, hb⟩
    refine ⟨⟨(cknock (cknock (cknock y.1)), y.2), ?_⟩, hb⟩
    have := a_word_runs_alike_after_the_common_knock w.2 _ _ (a_word_runs_alike_after_the_common_knock w.2 _ _
      (a_word_runs_alike_after_the_common_knock w.2 _ _ hy))
    simp only [four_common_knocks_are_none] at this
    exact this
  · rintro ⟨⟨y, hy⟩, hb⟩
    exact ⟨⟨_, a_word_runs_alike_after_the_common_knock w.2 _ _ hy⟩, hb⟩

/-- Raw states that read alike have the same paid futures, all of them. -/
theorem read_alike_is_followed_alike (x y : StM m n) (hx : x.2 = ∅) (hy : y.2 = ∅)
    (h : readAgainst (m.outs n x.1) = readAgainst (m.outs n y.1)) : CtAny m eps C n x = CtAny m eps C n y := by
  have knocks : ∀ (k : ℕ) (x : StM m n), ∃ z : StM m n, m.outs n z.1 = cknock^[k] (m.outs n x.1) ∧ z.2 = x.2 ∧ CtAny m eps C n z = CtAny m eps C n x := by
    intro k x
    induction k with
    | zero => exact ⟨x, rfl, rfl, rfl⟩
    | succ k ih =>
        obtain ⟨z, h1, h2, h3⟩ := ih
        refine ⟨(m.act n (commonHold (n + 1)) z.1, z.2), ?_, h2, (the_common_knock_is_followed_alike m eps C z).trans h3⟩
        rw [m.acts, the_common_hold_is_the_common_knock, h1, Function.iterate_succ_apply']
  obtain ⟨k, a0, a1⟩ := some_common_knocks_bring_a_ring_to_its_first_state (m.outs n x.1)
  obtain ⟨k', b0, b1⟩ := some_common_knocks_bring_a_ring_to_its_first_state (m.outs n y.1)
  obtain ⟨u, u1, u2, u3⟩ := knocks k x
  obtain ⟨v, v1, v2, v3⟩ := knocks k' y
  rw [← u3, ← v3, AnyRule.what_can_follow_is_read_off_the_outputs, AnyRule.what_can_follow_is_read_off_the_outputs]
  refine congrArg _ (Prod.ext ?_ (by show u.2 = v.2; rw [u2, v2, hx, hy]))
  show m.outs n u.1 = m.outs n v.1
  have ra : readAgainst (m.outs n u.1) = readAgainst (m.outs n v.1) := by
    rw [u1, v1, reading_after_any_common_knocks, reading_after_any_common_knocks, h]
  have fu := (read_against_one_more_ring_the_common_knock_changes_nothing (m.outs n u.1)).2.2 (by rw [u1]; exact a0) (by rw [u1]; exact a1)
  have fv := (read_against_one_more_ring_the_common_knock_changes_nothing (m.outs n v.1)).2.2 (by rw [v1]; exact b0) (by rw [v1]; exact b1)
  funext p
  obtain ⟨r, b⟩ := p
  refine Fin.cases ?_ (fun r => ?_) r
  · cases b
    · rw [u1, v1, a0, b0]
    · rw [u1, v1, a1, b1]
  · exact (fu (r, b)).symm.trans ((congrFun ra (r, b)).trans (fv (r, b)))

variable (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

include hC in
/-- **1. A raw state's form is its whole future.** Every word that can be done and paid for after the one can be done and paid for after the other, exactly when
their forms are one. -/
theorem the_raw_form_is_the_whole_future (x y : Raw m n) : CtAny m eps C n x.1 = CtAny m eps C n y.1 ↔ rawForm m n x = rawForm m n y := by
  rw [one_form_exactly_when_read_alike]
  refine ⟨fun h => ?_, fun h => read_alike_is_followed_alike m eps C x.1 y.1 x.2 y.2 h⟩
  have up : ∀ x y : Raw m n, CtAny m eps C n x.1 = CtAny m eps C n y.1 → ∀ o, rawReading m n x o = true → rawReading m n y o = true := by
    intro x y hx o ho
    have c := (AnyRule.the_completed_run m eps C hC [] x.1 x.2).2.1
    rw [hx] at c
    obtain ⟨z, r⟩ := c.1
    exact drawings_need m _ y.1 z r o (Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ho⟩))
  funext o
  exact Bool.eq_iff_iff.2 ⟨up x y h o, up y x h.symm o⟩

/-- **2. Every reading is had,** of a raw state that a word from the seat reaches with no record kept. -/
theorem every_raw_form_is_reached (v : Outs n) : ∃ (W : Word Fr n n) (x : Raw m n), resource n ⟨n, W⟩ = ∅ ∧ Executes (stepAny m) W (seatM m n) x.1 ∧ rawReading m n x = v := by
  obtain ⟨z, h1, h2, h3⟩ := AnyRule.holds_run m [fromSeat v] (seatM m n) rfl
  refine ⟨after [fromSeat v] (Word.nil n), ⟨z, h1⟩, rfl, h3 (Word.nil n) z rfl, ?_⟩
  show readAgainst (m.outs n z.1) = v
  rw [h2, show readAgainst (m.outs n (seatM m n).1) = fun _ => true from funext (seatM_reads m n)]
  exact every_reading_is_reached_from_the_seat v

end

variable (e : ℝ) (he : 0 < e) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

theorem nothing_done : runNum [([] : List (RMove n))] = 1 := by simp [runNum, ract]

theorem against_itself (x : Fin n → ℂ) (h : twoEnded x x 1 = 0) : x = 0 := by
  have s : ∑ i, Complex.normSq (x i) = 0 := by
    rw [← h]
    simp [twoEnded, dotProduct, Complex.normSq_apply]
  funext i
  exact Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg _).1 s i (Finset.mem_univ i))

include he hT in
/-- **3. The carrier is the number.** Two families are told alike exactly when their numbers are one. The idle run is enough. -/
theorem told_alike_exactly_when_one_number (P P' : List (Outs n)) : ToldAlike e T P P' ↔ famNum P = famNum P' := by
  refine ⟨fun h => ?_, fun h E S => by rw [runScore_eq e T hT, runScore_eq e T hT, h]⟩
  let g : (Fin n → ℂ) → (Fin n → ℂ) →ₗ[ℝ] ℝ := fun x =>
    { toFun := fun y => twoEnded x y 1
      map_add' := fun a b => by simp [twoEnded, star_add, add_dotProduct]
      map_smul' := fun c a => by simp [twoEnded, smul_dotProduct] }
  have k : g (famNum P) = g (famNum P') := APFSib.SaidInBills.told_by_the_families _ _ fun E => by
    have q := h E [[]]
    rw [runScore_eq e T hT, runScore_eq e T hT, nothing_done] at q
    exact mul_left_cancel₀ he.ne' q
  have z := congrArg (fun f : (Fin n → ℂ) →ₗ[ℝ] ℝ => f (famNum P - famNum P')) k
  refine sub_eq_zero.1 (against_itself _ ?_)
  have z' : twoEnded (famNum P) (famNum P - famNum P') 1 = twoEnded (famNum P') (famNum P - famNum P') 1 := z
  have d : twoEnded (famNum P - famNum P') (famNum P - famNum P') 1 =
      twoEnded (famNum P) (famNum P - famNum P') 1 - twoEnded (famNum P') (famNum P - famNum P') 1 := by simp [twoEnded]; ring
  rw [d, z', sub_self]

theorem told_alike_is_an_equivalence : Equivalence (ToldAlike e T) := ⟨fun _ _ _ => rfl, fun h E S => (h E S).symm, fun h h' E S => (h E S).trans (h' E S)⟩

theorem one_on_the_carrier (P P' : List (Outs n)) : carried e T P = carried e T P' ↔ ToldAlike e T P P' :=
  Equivalence.quot_mk_eq_iff (told_alike_is_an_equivalence e T) P P'

include he hT in
/-- **4. A family keeps its signed counts and no more.** These are the counts that K1's end speaks of. -/
theorem the_carrier_keeps_the_counts (P P' : List (Outs n)) : carried e T P = carried e T P' ↔ ∀ i, oriented P i = oriented P' i :=
  (one_on_the_carrier e T P P').trans ((told_alike_exactly_when_one_number e he T hT P P').trans (same_counts_iff_same_number P P').symm)

include he hT in
/-- **5. One raw state on the carrier** is its raw form: neither tells more than the other. -/
theorem one_raw_state_on_the_carrier (m : Made) (x y : Raw m n) :
    carried e T [rawReading m n x] = carried e T [rawReading m n y] ↔ rawForm m n x = rawForm m n y := by
  have one : ∀ o : Outs n, famNum [o] = phases o := fun o => by simp [famNum]
  rw [one_on_the_carrier, told_alike_exactly_when_one_number e he T hT, one, one, one_form_exactly_when_read_alike]
  exact ⟨phases_tell_all, fun h => by rw [h]⟩

include he hT in
/-- **6. The number on the carrier.** Each point of the carrier has one number and no two points have the same. Families side by side add, a family of runs acts by its matrix, and
the completed score is the two-ended score of the two numbers. -/
theorem the_number_on_the_carrier : ∃ N : Carrier e T → (Fin n → ℂ), Function.Injective N ∧ (∀ P, N (carried e T P) = famNum P) ∧
    (∀ P Q, N (carried e T (P ++ Q)) = N (carried e T P) + N (carried e T Q)) ∧
    (∀ S P, N (carried e T (endsAfter S P)) = runNum S *ᵥ N (carried e T P)) ∧
    ∀ E S P, runScore e T E S P = e * twoEnded (N (carried e T P)) (N (carried e T E)) (runNum S) := by
  refine ⟨Quot.lift famNum fun P P' h => (told_alike_exactly_when_one_number e he T hT P P').1 h, ?_, fun _ => rfl, fun P Q => famNum_append P Q,
    fun S P => endsAfter_num S P, fun E S P => runScore_eq e T hT E S P⟩
  intro a b
  induction a using Quot.ind with
  | _ P =>
  induction b using Quot.ind with
  | _ P' =>
  intro h
  exact Quot.sound ((told_alike_exactly_when_one_number e he T hT P P').2 h)

/-- **7. No carrier is less, and one that keeps nothing else is this one** (after Seeker 374). Let anything at all be kept of a family. If the scores can be told from it, families kept alike are
one here. If it also keeps nothing that no score tells, it is the carrier, point for point. -/
theorem no_carrier_is_less {K : Type*} (kept : List (Outs n) → K) (enough : ∀ P P', kept P = kept P' → ToldAlike e T P P') :
    (∀ P P', kept P = kept P' → carried e T P = carried e T P') ∧
      ((∀ P P', ToldAlike e T P P' → kept P = kept P') → ∃ F : Carrier e T → K, Function.Injective F ∧ ∀ P, F (carried e T P) = kept P) := by
  refine ⟨fun P P' h => (one_on_the_carrier e T P P').2 (enough P P' h), fun only => ⟨Quot.lift kept only, ?_, fun _ => rfl⟩⟩
  intro a b
  induction a using Quot.ind with
  | _ P =>
  induction b using Quot.ind with
  | _ P' =>
  intro h
  exact Quot.sound (enough P P' h)

theorem the_same_score (x y : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) : twoEnded x y M = Seeker.Raw373.evaluate x y M := by
  rw [Seeker.Raw374.expand]
  show (star y ⬝ᵥ (M *ᵥ x)).re = _
  rw [dotProduct, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]; rfl

include he hT in
/-- **8. The shadow** (after Seeker 374). A family scored only against itself, after every family of runs, is told up to one common unit number, and no nearer. -/
theorem the_shadow (P P' : List (Outs n)) :
    (∀ S : List (List (RMove n)), runScore e T P S P = runScore e T P' S P') ↔ ∃ u : ℂ, u * star u = 1 ∧ ∀ i, famNum P' i = u * famNum P i := by
  refine Iff.trans ⟨fun h => ?_, fun h S => ?_⟩ (Seeker.Raw374.orbit (famNum P) (famNum P'))
  · have k : twoEnded (famNum P) (famNum P) = twoEnded (famNum P') (famNum P') := APFSib.SaidInBills.told_by_the_runs _ _ fun w => by
      have q := h [w]
      rw [runScore_eq e T hT, runScore_eq e T hT, APFSib.SaidInBills.of_one_run] at q
      exact mul_left_cancel₀ he.ne' q
    exact LinearMap.ext fun M => by rw [← the_same_score, ← the_same_score, k]
  · rw [runScore_eq e T hT, runScore_eq e T hT, the_same_score, the_same_score, h]

theorem the_other_way_up (P : List (Outs n)) : famNum (P.map fun o p => !o p) = -famNum P := by
  have one : ∀ o : Outs n, phases (fun p => !o p) = -phases o := fun o => by
    funext r
    simp only [phases, Pi.neg_apply]
    cases o (r, false) <;> cases o (r, true) <;> simp [ph]
  induction P with
  | nil => simp [famNum]
  | cons o P ih =>
      have c : ∀ (o : Outs n) (P : List (Outs n)), famNum (o :: P) = phases o + famNum P := fun o P => by simp [famNum]
      rw [List.map_cons, c, c, one, ih]; abel

theorem every_even_number_is_had (a b : Fin n → ℤ) : ∃ P : List (Outs n), famNum P = fun r => 2 * ((a r : ℂ) + b r * Complex.I) := by
  classical
  -- the numbers that families have: they add, and each has its reverse
  let G : AddSubgroup (Fin n → ℂ) :=
    { carrier := Set.range famNum
      zero_mem' := ⟨[], by simp [famNum]⟩
      add_mem' := by rintro _ _ ⟨P, rfl⟩ ⟨Q, rfl⟩; exact ⟨P ++ Q, famNum_append P Q⟩
      neg_mem' := by rintro _ ⟨P, rfl⟩; exact ⟨_, the_other_way_up P⟩ }
  have m : (∑ r, ((-a r) • (Pi.single r (-2 : ℂ) : Fin n → ℂ) + b r • (Pi.single r (2 * Complex.I) : Fin n → ℂ))) ∈ G := by
    refine AddSubgroup.sum_mem _ fun r _ => ?_
    obtain ⟨⟨P, hP⟩, Q, hQ⟩ := APFSib.SaidInBills.some_family_is_on_one_ring_alone r
    have p : (Pi.single r (-2 : ℂ) : Fin n → ℂ) ∈ G := ⟨P, hP⟩
    have q : (Pi.single r (2 * Complex.I) : Fin n → ℂ) ∈ G := ⟨Q, hQ⟩
    exact add_mem (zsmul_mem p _) (zsmul_mem q _)
  obtain ⟨P, hP⟩ := m
  refine ⟨P, hP.trans ?_⟩
  funext k
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single k (fun r _ hr => by simp [Pi.single_eq_of_ne (Ne.symm hr)]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [Pi.single_eq_same, zsmul_eq_mul]
  push_cast; ring

/-- **9. Every vector is approached** (Seeker 374 showed it with the older rule for a kept record; here no rule is used): by the numbers of families, each over how many references it has. -/
theorem every_vector_is_approached (x : Fin n → ℂ) (d : ℝ) (hd : 0 < d) :
    ∃ (P : List (Outs n)) (L : ℕ), 1 ≤ L ∧ ∀ r, dist ((L : ℝ)⁻¹ • famNum P r) (x r) < d := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / d)
  have k0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  obtain ⟨P, hP⟩ := every_even_number_is_had (fun r => round ((k : ℝ) * (x r).re / 2)) fun r => round ((k : ℝ) * (x r).im / 2)
  refine ⟨P, k, by exact_mod_cast k0, fun r => ?_⟩
  have near : ∀ t : ℝ, |(k : ℝ)⁻¹ * (2 * (round ((k : ℝ) * t / 2) : ℝ)) - t| ≤ (k : ℝ)⁻¹ := fun t => by
    have q := abs_sub_round ((k : ℝ) * t / 2)
    have e : (k : ℝ)⁻¹ * (2 * (round ((k : ℝ) * t / 2) : ℝ)) - t = -((k : ℝ)⁻¹ * 2 * ((k : ℝ) * t / 2 - round ((k : ℝ) * t / 2))) := by
      field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ)⁻¹ * 2)]
    nlinarith [inv_pos.2 k0]
  have small : (k : ℝ)⁻¹ + (k : ℝ)⁻¹ < d := by
    have : 2 / (k : ℝ) < d := (div_lt_comm₀ hd k0).1 hk
    calc (k : ℝ)⁻¹ + (k : ℝ)⁻¹ = 2 / k := by ring
      _ < d := this
  rw [hP, Complex.dist_eq]
  refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) (lt_of_le_of_lt (add_le_add ?_ ?_) small)
  · have := near (x r).re
    simpa using this
  · have := near (x r).im
    simpa using this

theorem raw_forms_make_every_vector (m : Made) : LinearMap.range (combined m n) = ⊤ := by
  classical
  have one : ∀ o : Outs n, phases o ∈ LinearMap.range (combined m n) := fun o => by
    obtain ⟨a, _, ha⟩ := APFBuilder.OccupantRebuilt.every_combination m n o
    exact ⟨Finsupp.single (⟨(a, ∅), rfl⟩ : Raw m n) 1, by
      rw [combined, Finsupp.linearCombination_single, one_smul]; exact congrArg phases ha⟩
  have fam : ∀ P : List (Outs n), famNum P ∈ LinearMap.range (combined m n) := fun P => by
    induction P with
    | nil => simp [famNum]
    | cons o P ih =>
        have c : famNum (o :: P) = phases o + famNum P := by simp [famNum]
        rw [c]; exact add_mem (one o) ih
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ r, ((-(x r).re / 2) • (Pi.single r (-2 : ℂ) : Fin n → ℂ) + ((x r).im / 2) • (Pi.single r (2 * Complex.I) : Fin n → ℂ)) := by
    funext k
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single k (fun r _ hr => by simp [Pi.single_eq_of_ne (Ne.symm hr)]) (fun h' => absurd (Finset.mem_univ _) h')]
    simp only [Pi.single_eq_same]
    apply Complex.ext <;> simp
  rw [hx]
  refine Submodule.sum_mem _ fun r _ => ?_
  obtain ⟨⟨P, hP⟩, Q, hQ⟩ := APFSib.SaidInBills.some_family_is_on_one_ring_alone r
  exact add_mem (Submodule.smul_mem _ _ (hP ▸ fam P)) (Submodule.smul_mem _ _ (hQ ▸ fam Q))

include he hT in
/-- What every test reads as nothing is just what makes the number nought. -/
theorem nothing_to_every_test_is_nought (m : Made) : LinearMap.ker (prepReads (rawScore e T m)) = LinearMap.ker (combined m n) := by
  have one : ∀ o : Outs n, famNum [o] = phases o := fun o => by simp [famNum]
  let g : (Fin n → ℂ) → (Fin n → ℂ) →ₗ[ℝ] ℝ := fun x =>
    { toFun := fun y => twoEnded x y 1
      map_add' := fun a b => by simp [twoEnded, star_add, add_dotProduct]
      map_smul' := fun c a => by simp [twoEnded, smul_dotProduct] }
  let f : Raw m n → (Fin n → ℂ) →ₗ[ℝ] ℝ := fun y =>
    { toFun := fun x => twoEnded x (phases (rawReading m n y)) 1
      map_add' := fun a b => by simp [twoEnded, dotProduct_add]
      map_smul' := fun c a => by simp [twoEnded, dotProduct_smul] }
  have k : ∀ (c : Raw m n →₀ ℝ) (y : Raw m n), prepReads (rawScore e T m) c y = e * twoEnded (combined m n c) (phases (rawReading m n y)) 1 := by
    intro c y
    show _ = e * f y (combined m n c)
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, Pi.add_apply, ha, hb, map_add, map_add, mul_add]
    | single x t =>
        have q : rawScore e T m y x = e * f y (phases (rawReading m n x)) := by
          show runScore e T _ _ _ = _
          rw [runScore_eq e T hT, nothing_done, one, one]; rfl
        rw [combined, Finsupp.linearCombination_single, map_smul, smul_eq_mul]
        have p : prepReads (rawScore e T m) (Finsupp.single x t) y = t * rawScore e T m y x := by
          simp [prepReads]
        rw [p, q]; ring
  ext c
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  refine ⟨fun h => against_itself _ ?_, fun h => funext fun y => by rw [k, h]; simp [twoEnded]⟩
  have z : g (combined m n c) ∘ₗ combined m n = 0 := by
    refine Finsupp.lhom_ext fun y t => ?_
    have q := (k c y).symm.trans (congrFun h y)
    have q' : twoEnded (combined m n c) (phases (rawReading m n y)) 1 = 0 := (mul_eq_zero.1 q).resolve_left he.ne'
    rw [LinearMap.comp_apply, combined, Finsupp.linearCombination_single, map_smul]
    show t • twoEnded _ _ 1 = _
    rw [← combined, q', smul_zero]; rfl
  exact LinearMap.congr_fun z c

include he hT in
/-- **10. Paper 5's carrier is made of raw forms, and is all the vectors.** Paper 5 builds the space of preparations from K1's score alone: the combinations of preparations, less those that every
test reads as nothing. For the occupant's raw states that space is all the vectors of `n` complex numbers. Each raw state's class is the number of its raw form, and two raw states have
one class exactly when their raw forms are one. -/
theorem Paper_5s_carrier_is_made_of_raw_forms (m : Made) : ∃ Φ : VP (rawScore e T m) ≃ₗ[ℝ] (Fin n → ℂ),
    (∀ x, Φ (prepClass (rawScore e T m) x) = phases (rawReading m n x)) ∧
      ∀ x y, prepClass (rawScore e T m) x = prepClass (rawScore e T m) y ↔ rawForm m n x = rawForm m n y := by
  let Φ : VP (rawScore e T m) ≃ₗ[ℝ] (Fin n → ℂ) :=
    (Submodule.quotEquivOfEq _ _ (nothing_to_every_test_is_nought e he T hT m)).trans
      ((combined m n).quotKerEquivOfSurjective (LinearMap.range_eq_top.1 (raw_forms_make_every_vector m)))
  have h : ∀ x, Φ (prepClass (rawScore e T m) x) = phases (rawReading m n x) := fun x => by
    show combined m n (Finsupp.single x 1) = _
    rw [combined, Finsupp.linearCombination_single, one_smul]
  refine ⟨Φ, h, fun x y => ?_⟩
  rw [one_form_exactly_when_read_alike, ← Φ.injective.eq_iff, h, h]
  exact ⟨phases_tell_all, fun q => by rw [q]⟩

section

open APFSib.K2FixedClose APFSib.K2OneRun APFSib.K1Experiments

open scoped ComplexOrder

variable [ru : AfterARecord] (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

include hC hT in
/-- **K2's carrier is the raw form of the occupant,** on held rings, with the rule for a kept record left open. -/
theorem the_carrier_is_the_raw_form (he : 0 < e) :
    -- of two raw states: every word that can be done and paid for, the form, and the place on the carrier tell just the same
    (∀ x y : Raw m n, (CtAny m e C n x.1 = CtAny m e C n y.1 ↔ rawForm m n x = rawForm m n y) ∧
      (carried (e : ℝ) T [rawReading m n x] = carried (e : ℝ) T [rawReading m n y] ↔ rawForm m n x = rawForm m n y)) ∧
    -- Paper 5's own carrier, built from K1's score of raw states alone, is all the vectors; each raw state's class is the number of its raw form, and is told by the form
    (∃ Φ : VP (rawScore (e : ℝ) T m) ≃ₗ[ℝ] (Fin n → ℂ), (∀ x, Φ (prepClass (rawScore (e : ℝ) T m) x) = phases (rawReading m n x)) ∧
      ∀ x y, prepClass (rawScore (e : ℝ) T m) x = prepClass (rawScore (e : ℝ) T m) y ↔ rawForm m n x = rawForm m n y) ∧
    -- every reading is had, of a raw state that a word from the seat reaches with no record kept
    (∀ v : Outs n, ∃ (W : Word Fr n n) (x : Raw m n), resource n ⟨n, W⟩ = ∅ ∧ Executes (stepAny m) W (seatM m n) x.1 ∧ rawReading m n x = v) ∧
    -- a family of them keeps its signed counts and no more, the counts of K1's end
    (∀ P P' : List (Outs n), carried (e : ℝ) T P = carried (e : ℝ) T P' ↔ ∀ i, oriented P i = oriented P' i) ∧
    -- each point of the carrier has its own number; families side by side add, runs act by their matrices, and the score is the two-ended score
    (∃ N : Carrier (e : ℝ) T → (Fin n → ℂ), Function.Injective N ∧ (∀ P, N (carried (e : ℝ) T P) = famNum P) ∧
      (∀ P Q, N (carried (e : ℝ) T (P ++ Q)) = N (carried (e : ℝ) T P) + N (carried (e : ℝ) T Q)) ∧
      (∀ S P, N (carried (e : ℝ) T (endsAfter S P)) = runNum S *ᵥ N (carried (e : ℝ) T P)) ∧
      ∀ E S P, runScore (e : ℝ) T E S P = e * twoEnded (N (carried (e : ℝ) T P)) (N (carried (e : ℝ) T E)) (runNum S)) ∧
    -- whatever else is kept of a family, if the scores can be told from it, it holds the carrier; and it is the carrier if it keeps nothing that no score tells
    (∀ (K : Type) (kept : List (Outs n) → K), (∀ P P', kept P = kept P' → ToldAlike (e : ℝ) T P P') →
      (∀ P P', kept P = kept P' → carried (e : ℝ) T P = carried (e : ℝ) T P') ∧
        ((∀ P P', ToldAlike (e : ℝ) T P P' → kept P = kept P') → ∃ F : Carrier (e : ℝ) T → K, Function.Injective F ∧ ∀ P, F (carried (e : ℝ) T P) = kept P)) ∧
    -- scored only against itself, a family is told up to one common unit number: the shadow
    (∀ P P' : List (Outs n), (∀ S : List (List (RMove n)), runScore (e : ℝ) T P S P = runScore (e : ℝ) T P' S P') ↔
      ∃ u : ℂ, u * star u = 1 ∧ ∀ i, famNum P' i = u * famNum P i) ∧
    -- vectors that no family has: each is approached by families over their references, and the score there is the one real-linear reading that is the bill of every family
    (∀ (x : Fin n → ℂ) (d : ℝ), 0 < d → ∃ (P : List (Outs n)) (L : ℕ), 1 ≤ L ∧ ∀ r, dist ((L : ℝ)⁻¹ • famNum P r) (x r) < d) ∧
    ∀ β : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ,
      (∀ (E P : List (Outs n)) (S : List (List (RMove n))), β (famNum P) (famNum E) (runNum S) = runScore (e : ℝ) T E S P / e) →
        ∀ x y M, β x y M = twoEnded x y M := by
  have en : (0 : ℝ) < e := by exact_mod_cast he
  exact ⟨fun x y => ⟨the_raw_form_is_the_whole_future m e C hC x y, one_raw_state_on_the_carrier _ en T hT m x y⟩, Paper_5s_carrier_is_made_of_raw_forms _ en T hT m, every_raw_form_is_reached m,
    the_carrier_keeps_the_counts _ en T hT, the_number_on_the_carrier _ en T hT, fun K kept enough => no_carrier_is_less _ T kept enough,
    the_shadow _ en T hT, every_vector_is_approached,
    fun β h x y M => APFSib.SaidInBills.at_any_numbers_it_is_the_bills_and_no_more _ en T hT β h x y M⟩

include hC hT in
/-- **K2 with its carrier said.** First that its carrier is the raw form of the occupant, then K2's clauses as they stand in `K2_for_any_rule`, word for word. -/
theorem K2_with_its_carrier (he : 0 < e) (hn : 2 ≤ n) :
    type_of% (the_carrier_is_the_raw_form T hT m e C hC he) ∧
    -- the closed-boundary architecture
    (∀ W : Word Fr n n, ((∀ x : StM m n, x.2 = ∅ → ∃ y, Executes (stepAny m) W x y) ↔ resource n ⟨n, W⟩ = ∅) ∧
      (resource n ⟨n, W⟩ = ∅ → ∃ H : Hold (n + 1), (∀ x y : StM m n, Executes (stepAny m) W x y → m.outs n y.1 = H.act (m.outs n x.1)) ∧
        (RespectsMerging H ↔ ∃ w : List (RMove n), ∀ x y : StM m n, Executes (stepAny m) W x y →
          readAgainst (m.outs n y.1) = doneTo (holdsOf w) (readAgainst (m.outs n x.1))))) ∧
    -- strong contextual congruence
    (∀ S S' : List (List (RMove n)), StrongEq (e : ℝ) T S S' →
      (∀ V Un, StrongEq (e : ℝ) T (through V S Un) (through V S' Un)) ∧
        ∀ R R', StrongEq (e : ℝ) T R R' → StrongEq (e : ℝ) T (S ++ R) (S' ++ R')) ∧
    -- completed-record context totality
    (∀ w w' : List (RMove n), (∀ o p, runScore (e : ℝ) T [o] [w] [p] = runScore (e : ℝ) T [o] [w'] [p]) ↔
      ∀ (v : Word Fr n n) (x : StM m n), x.2 = ∅ →
        ((∃ y, Executes (stepAny m) (after (holdsOf w) v) x y) ↔ ∃ y, Executes (stepAny m) (after (holdsOf w') v) x y)) ∧
    (∀ S S' : List (List (RMove n)), (∀ o p, runScore (e : ℝ) T [o] S [p] = runScore (e : ℝ) T [o] S' [p]) ↔
      ∀ P i, oriented (endsAfter S P) i = oriented (endsAfter S' P) i) ∧
    -- linear score separation, and the full involutive readout quotient
    (∀ X : Formal n, X ∈ nullCont (e : ℝ) T ↔ X ∈ nullScore (e : ℝ)) ∧
    (Function.Surjective (mat n) ∧ (∀ X, mat n X = 0 ↔ X ∈ nullCont (e : ℝ) T) ∧ (∀ X, mat n (walkBack n X).unop = (mat n X)ᴴ)) ∧
    -- every question descends to the strong classes, of the runs and of the preparations
    (∀ (L : ℕ) (S S' : List (List (RMove n))), StrongEq (e : ℝ) T S S' → ∀ P P' : List (Outs n), (∀ i, oriented P i = oriented P' i) →
      shareAt (e : ℝ) T L P S = shareAt (e : ℝ) T L P' S' ∧ effectAt L S = effectAt L S') ∧
    -- it is the state's reading of its effect, and may be asked exactly where that is sound
    (∀ L, 1 ≤ L → ∀ S : List (List (RMove n)), (∀ P : Prep n, shareAt (e : ℝ) T L P.1 S = stateOf P (effectAt L S)) ∧
      ((∀ P : Prep n, 0 ≤ shareAt (e : ℝ) T L P.1 S ∧ shareAt (e : ℝ) T L P.1 S ≤ 1) ↔
        (effectAt L S).PosSemidef ∧ (1 - effectAt L S).PosSemidef) ∧
      ((∃ S', StrongEq (e : ℝ) T S S' ∧ S'.length ≤ L) → (effectAt L S).PosSemidef ∧ (1 - effectAt L S).PosSemidef)) ∧
    -- physical realization: one loop from the seat with one close; a share of whole bills; every self-adjoint class
    (∀ b w : List (RMove n), CtAny m e C n (seatM m n) ⟨n, testWord (loop b w) (marked (doneTo (loop b w) fun _ => true))⟩ ∧
      (calibration e n (resource n ⟨n, testWord (loop b w) (marked (doneTo (loop b w) fun _ => true))⟩) : ℝ) /
          (calibration e n (resource n (whole n).val) : ℝ) =
        stateOf ⟨[doneTo (holdsOf b) fun _ => true], a_single_preparation_is_not_nothing (le_trans one_le_two hn) _⟩ (effectAt 1 [w])) ∧
    (∀ S : List (List (RMove n)), S ≠ [] → ∀ x : StM m n, x.2 = ∅ → let p := readAgainst (m.outs n x.1)
      shareAt (e : ℝ) T S.length [p] S = (S.map (billOf e T p)).sum / (S.length * (calibration e n (resource n (whole n).val) : ℝ))) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℂ, Aᴴ = A → A ∈ Submodule.span ℝ (Set.range fun w : List (RMove n) => effectAt 1 [w])) ∧
    -- the certain effect
    ((∀ L, 1 ≤ L → effectAt L (reference n L) = 1 ∧ ∀ P : Prep n, shareAt (e : ℝ) T L P.1 (reference n L) = 1) ∧
      (∀ E : Matrix (Fin n) (Fin n) ℂ, Eᴴ = E → (∀ P : Prep n, stateOf P E = 1) → E = 1) ∧
      ∀ p : Outs n, testWord (T p) (marked (doneTo (T p) p)) ≠ Word.nil n) ∧
    -- order soundness
    (∀ E : Matrix (Fin n) (Fin n) ℂ, Eᴴ = E → (∀ P : Prep n, 0 ≤ stateOf P E ∧ stateOf P E ≤ 1) → E.PosSemidef ∧ (1 - E).PosSemidef) ∧
    -- every state extends to a positive unital one, by one density
    ∀ L : List (Prep n), L ≠ [] → stateOfMany L 1 = 1 ∧ (∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef → 0 ≤ stateOfMany L A) ∧
      (densityOfMany L).PosSemidef ∧ (densityOfMany L).trace = 1 ∧ ∀ X, stateOfMany L X = (densityOfMany L * X).trace.re :=
  ⟨the_carrier_is_the_raw_form T hT m e C hC he, K2_for_any_rule T hT m e C hC he hn⟩

end

end APFBuilder.RawCarrier
