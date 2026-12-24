/-
name: APFBuilder_On_held_rings_the_ends_of_the_circle_and_the_field_and_the_older_K5_end_hold_with_no_premise_on_links_or_places_or_axes_and_three_questions_settle_what_two_rings_hold
title: On held rings the ends of the circle and the field and the older K5 end hold with no premise on links or places or axes, and three questions settle what two rings hold
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, three older ends derived on held rings (Closet builder/658), 23 December 2026. Research, carried under record 196. Definitions are placed apart from theorems.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. a_link_acts_as_its_number, there_is_such_a_link, the_circles_end_on_held_rings.
 2. the_fields_end_on_held_rings.
 3. the_relay_is_two_runs, three_axes_and_back, the_turn_goes_round_the_axes, the_axes_are_unlike, told_by_its_ray, three_questions_settle_it, the_older_K5_end_on_two_held_rings.
note: A link is read as the ways it carries, crossed by the runs those ways give. A way with two headings is read as a member of two rings. That the grid of places has such links and such ways is not shown. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TheRunsALinkIsCrossedByTheTurnOntoTheNextAxisAsTwoMergedRunsAndTheQuestionAlongEachAxis

set_option autoImplicit false

namespace APFBuilder.Derived658

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K3OnTheOccupant APFSib.K5OnTheOccupant

open APFOriented APFOccupant.AnyRings

open APFPaper5.K1.SideAndRing APFOccupant.Crossings

variable {n : ℕ}

theorem ract_knocks (k : ℕ) : ract (knocks k) = Complex.I ^ k • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  induction k with
  | zero => simp [knocks, ract]
  | succ k ih =>
    rw [show knocks (k + 1) = RMove.knock 0 :: knocks k from rfl, ract, ih]
    ext i j; fin_cases i; fin_cases j
    simp [rmat, APFOccupant.RingWords.D, pow_succ, mul_comm]

theorem one_way_more (v : WayN 1) (l : List (WayN 1)) :
    numN (carriedBy (v :: l)) 0 = ⟨APFMark.Inside.signZ v.2.1, APFMark.Inside.signZ v.2.2⟩ + numN (carriedBy l) 0 := by
  obtain ⟨k, a, b⟩ := v
  obtain rfl : k = 0 := Subsingleton.elim _ _
  simp only [numN, carriedBy, List.count_cons, Nat.cast_add, Int.cast_add, add_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  cases a <;> cases b <;> simp

theorem number_of_one_way (v : WayN 1) :
    APFSib.K2OnTheOccupant.runNum (runsOfWay v) = (((⟨APFMark.Inside.signZ v.2.1, APFMark.Inside.signZ v.2.2⟩ : GaussianInt)) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  obtain ⟨k, a, b⟩ := v
  have i3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  simp only [APFSib.K2OnTheOccupant.runNum, runsOfWay, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ract_knocks, ← add_smul]
  congr 1
  cases a <;> cases b <;> simp [APFMark.Inside.signZ, GaussianInt.toComplex_def', i3]

/-- **The runs a link is crossed by have the number of the ways it carries.** -/
theorem number_of_a_link (l : List (WayN 1)) :
    APFSib.K2OnTheOccupant.runNum (runsOver l) = ((numN (carriedBy l) 0 : GaussianInt) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  induction l with
  | nil => simp [runsOver, APFSib.K2OnTheOccupant.runNum, numN, carriedBy]
  | cons v l ih =>
    rw [show runsOver (v :: l) = runsOfWay v ++ runsOver l from rfl, runNum_append, ih, number_of_one_way, one_way_more, ← add_smul, GaussianInt.toComplex_add]

/-- **1. A link acts as its number.** Whatever family of readings of the ring arrives, what crosses has its number multiplied by the number of the ways the link
carries. This was read of links under call 8. Here it is what the runs do. -/
theorem a_link_acts_as_its_number (l : List (WayN 1)) (P : List (Outs 1)) :
    famNum (endsAfter (runsOver l) P) = ((numN (carriedBy l) 0 : GaussianInt) : ℂ) • famNum P := by
  rw [endsAfter_num, number_of_a_link, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- **2. There is a link whose two sides survive in unequal amounts.** It carries two of one held way and one of another. This was call 30. -/
theorem there_is_such_a_link :
    omult oppN (carriedBy threeCarried) (0, false, false) ≠ 0 ∧ omult oppN (carriedBy threeCarried) (0, false, true) ≠ 0 ∧
      omult oppN (carriedBy threeCarried) (0, false, false) ≠ omult oppN (carriedBy threeCarried) (0, false, true) ∧
      omult oppN (carriedBy threeCarried) (0, false, false) ≠ -omult oppN (carriedBy threeCarried) (0, false, true) := by
  decide

/-- **3. The circle's end, with nothing supposed of links.** The turns that runs over the links make come near every point of the circle. -/
theorem the_circles_end_on_held_rings :
    (∀ (l : List (WayN 1)) (P : List (Outs 1)), famNum (endsAfter (runsOver l) P) = ((crossing l 1 : GaussianInt) : ℂ) • famNum P) ∧
    ∀ σ : GaussianInt →+* GaussianInt, DenseRange (fun w : List (List (WayN 1) × Bool) => APFOccupant.Crossings.turnOf (APFOccupant.Crossings.runNum crossing σ w)) :=
  ⟨fun l P => by rw [a_link_acts_as_its_number]; simp [crossing], fun σ =>
    APFOccupant.LinkActsAsItsNumber.the_circles_end_with_each_link_acting_as_its_number crossing carriedBy (fun _ _ => rfl) σ threeCarried there_is_such_a_link⟩

/-- **4. The field's end, for whatever family of contexts there is at each point.** One knock of all of it turns its number by a quarter, at every point at once,
and no question at any point sees it. Nothing is supposed of what a place is, so nothing of record 107 is used. -/
theorem the_fields_end_on_held_rings (e : ℝ) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) {Pt : Type*} (F : Pt → List (Outs n)) :
    (∀ p, famNum ((F p).map cknock) = Complex.I • famNum (F p)) ∧
    ∀ p L (S : List (List (RMove n))), shareAt e T L ((F p).map cknock) S = shareAt e T L (F p) S := by
  refine ⟨fun p => famNum_knocked (F p), fun p L S => ?_⟩
  have same : ∀ A : List (List (RMove n)), paidAt e T L ((F p).map cknock) A = paidAt e T L (F p) A := fun A => by
    rw [paidAt_eq e T hT, paidAt_eq e T hT, famNum_knocked]
    have t : ∀ (x : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ), twoEnded (Complex.I • x) (Complex.I • x) M = twoEnded x x M := fun x M => by
      simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul]
      simp
    rw [t, t]
  rw [shareAt, shareAt, same, same]

open APFSib.Place

/-- **5. The turn onto the next axis is two runs of the occupant, merged.** -/
theorem the_relay_is_two_runs : APFSib.K2OnTheOccupant.runNum relayRuns = relayM := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [APFSib.K2OnTheOccupant.runNum, relayRuns, ract, rmat, APFOccupant.RingWords.D, APFOccupant.RingWords.P, relayM, Matrix.mul_apply, Fin.sum_univ_two]

theorem a_side_is_two_runs (s : Bool) : APFSib.K2OnTheOccupant.runNum (sideRuns s) = (2 : ℂ) • sideM s := by
  ext i j
  cases s <;> fin_cases i <;> fin_cases j <;>
    simp [APFSib.K2OnTheOccupant.runNum, sideRuns, ract, rmat, APFOccupant.RingWords.D, sideM, ix, Matrix.single] <;> norm_num

theorem the_common_knock_is_one_run : APFSib.K2OnTheOccupant.runNum bothKnocked = Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [APFSib.K2OnTheOccupant.runNum, bothKnocked, ract, rmat, APFOccupant.RingWords.D]

/-- **6. Three axes, and then back.** Turned onto the next axis three times, every two-part number is itself again, but for one number the same for all. Once or
twice it is not. -/
theorem three_axes_and_back : relayM * relayM * relayM = (2 + 2 * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    (∀ c : ℂ, relayM ≠ c • 1) ∧ ∀ c : ℂ, relayM * relayM ≠ c • 1 := by
  refine ⟨?_, fun c h => ?_, fun c h => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [relayM, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals first | (ring_nf; done) | (ring_nf; simp; done) | (ring_nf; simp; ring)
  · have := congrFun (congrFun h 1) 0; simp [relayM] at this
  · have := congrFun (congrFun h 1) 0
    simp [relayM, Matrix.mul_apply, Fin.sum_univ_two] at this
    have q := congrArg Complex.re this; simp at q

theorem axis_is_one_run (k : Fin 3) : ract (axisRun k) = axisM k := by
  have i3 : Complex.I * (Complex.I * Complex.I) = -Complex.I := by simp
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [ract, rmat, axisRun, axisM, APFOccupant.RingWords.D, APFOccupant.RingWords.P, Matrix.mul_apply, Fin.sum_univ_two]

/-- **7. The turn takes the question along each axis to the question along the next,** round the three. -/
theorem the_turn_goes_round_the_axes : relayMᴴ * axisM 0 * relayM = (2 : ℂ) • axisM 1 ∧ relayMᴴ * axisM 1 * relayM = (2 : ℂ) • axisM 2 ∧
    relayMᴴ * axisM 2 * relayM = (2 : ℂ) • axisM 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [relayM, axisM, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf

/-- **8. No axis tells of another:** done one after the other, two of them differ from the other order by a turn right round. -/
theorem the_axes_are_unlike (j k : Fin 3) (h : j ≠ k) : axisM j * axisM k = -(axisM k * axisM j) := by
  ext a b
  fin_cases j <;> fin_cases k <;> first | exact absurd rfl h | (fin_cases a <;> fin_cases b <;> simp [axisM, Matrix.mul_apply, Fin.sum_univ_two])

theorem ray_after (S : Branch n) (P : List (Outs n)) :
    ray (endsAfter S P) = APFSib.K2OnTheOccupant.runNum S * ray P * (APFSib.K2OnTheOccupant.runNum S)ᴴ := by
  rw [ray, ray, endsAfter_num, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, star_mulVec]

/-- a reading of a family by a matrix is by its rank-one matrix -/
theorem by_the_ray (P : List (Outs n)) (A : Matrix (Fin n) (Fin n) ℂ) : twoEnded (famNum P) (famNum P) A = (A * ray P).trace.re := by
  rw [ray, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]; rfl

/-- **9. A family is told by its ray, and any one number over all of it is not seen.** Two families whose rays are one up to a positive size answer every
question alike. This was record 218's reading, and call 37's scale. -/
theorem told_by_its_ray (e : ℝ) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (P P' : List (Outs n)) (c : ℝ) (hc : 0 < c)
    (h : ray P' = (c : ℂ) • ray P) (L : ℕ) (S : List (List (RMove n))) : shareAt e T L P' S = shareAt e T L P S := by
  have pay : ∀ A : List (List (RMove n)), paidAt e T L P' A = c * paidAt e T L P A := fun A => by
    rw [paidAt_eq e T hT, paidAt_eq e T hT]
    have t : ∀ M : Matrix (Fin n) (Fin n) ℂ, twoEnded (famNum P') (famNum P') M = c * twoEnded (famNum P) (famNum P) M := fun M => by
      rw [by_the_ray, by_the_ray, h, Matrix.mul_smul, Matrix.trace_smul]; simp
    rw [t, t]; ring
  rw [shareAt, shareAt, pay, pay, mul_div_mul_left _ _ hc.ne']

/-- a two-part number's rank-one matrix is put together from its size and its readings along the three axes -/
theorem from_the_three (x : Fin 2 → ℂ) : vecMulVec x (star x) = (1 / 2 : ℂ) • (((twoEnded x x 1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    ((twoEnded x x (axisM 0) : ℝ) : ℂ) • axisM 0 + ((twoEnded x x (axisM 1) : ℝ) : ℂ) • axisM 1 + ((twoEnded x x (axisM 2) : ℝ) : ℂ) • axisM 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [twoEnded, axisM, vecMulVec_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two] <;> ring

/-- what the question of one run, asked against one run that does nothing, returns -/
theorem one_run_asked (e : ℝ) (he : 0 < e) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (P : Prep n) (w : List (RMove n)) :
    shareAt e T 1 P.1 [w] = 1 / 2 + twoEnded (famNum P.1) (famNum P.1) (ract w) / (2 * twoEnded (famNum P.1) (famNum P.1) 1) := by
  have hs := size_pos P
  rw [shareAt, paidAt_eq e T hT, paidAt_eq e T hT, reference_num, show APFSib.K2OnTheOccupant.runNum [w] = ract w by simp [APFSib.K2OnTheOccupant.runNum]]
  simp only [Nat.cast_one, one_smul, one_mul]
  field_simp
  ring

/-- **10. And nothing more than the three.** Two families on two rings answer every question alike as soon as they answer the three alike, the one along each
axis. So what a way with two headings holds is one two-part number, read along each of three axes, up to a phase and a size. This was the ruling of 19
November, 13:31. -/
theorem three_questions_settle_it (e : ℝ) (he : 0 < e) (T : Outs 2 → List (Hold 2)) (hT : ∀ o, Tests (T o) o) (P P' : Prep 2) :
    (∀ k, shareAt e T 1 P.1 [axisRun k] = shareAt e T 1 P'.1 [axisRun k]) ↔ ∀ L (S : List (List (RMove 2))), shareAt e T L P.1 S = shareAt e T L P'.1 S := by
  refine ⟨fun h L S => (told_by_its_ray e T hT P.1 P'.1 (twoEnded (famNum P'.1) (famNum P'.1) 1 / twoEnded (famNum P.1) (famNum P.1) 1)
    (div_pos (size_pos P') (size_pos P)) ?_ L S).symm, fun h k => h 1 _⟩
  have s := size_pos P
  have s' := size_pos P'
  have t : ∀ k, twoEnded (famNum P'.1) (famNum P'.1) (axisM k) =
      twoEnded (famNum P'.1) (famNum P'.1) 1 / twoEnded (famNum P.1) (famNum P.1) 1 * twoEnded (famNum P.1) (famNum P.1) (axisM k) := fun k => by
    have q := h k
    rw [one_run_asked e he T hT, one_run_asked e he T hT, axis_is_one_run] at q
    field_simp at q ⊢
    linarith
  have c : (twoEnded (famNum P.1) (famNum P.1) 1 : ℂ) ≠ 0 := by exact_mod_cast s.ne'
  rw [ray, ray, from_the_three (famNum P'.1), from_the_three (famNum P.1), t 0, t 1, t 2]
  push_cast
  simp only [smul_add, smul_smul]
  congr 1
  · congr 1
    · congr 1
      · congr 1; field_simp
      · congr 1; ring
    · congr 1; ring
  · congr 1; ring

/-- **11. The older K5 end's maps are events of the fragment.** The turn onto the next axis, measured against two, keeps every trace. The two sides, asked
together, keep it too. The common knock does nothing. Each is a sum of conjugations and stays positive beside every reference. -/
theorem the_moves_are_events :
    (actOf 2 1 [relayRuns] = (1 / 2 : ℂ) • conjBy relayM ∧ ∀ Z, (actOf 2 1 [relayRuns] Z).trace = Z.trace) ∧
    ((∀ s, actOf 1 2 [sideRuns s] = conjBy (sideM s)) ∧ ∀ Z, (actOf 1 2 [sideRuns true, sideRuns false] Z).trace = Z.trace) ∧
    (∀ Z, actOf 1 1 [bothKnocked] Z = Z) ∧
    ∀ (N L : ℕ) (E : Event 2), APFSib.K5OnTheOccupant.IsSumOfConjugations (actOf N L E) ∧ CompletelyPositive (actOf N L E) := by
  have relay : actOf 2 1 [relayRuns] = (1 / 2 : ℂ) • conjBy relayM := by
    simp [actOf, the_relay_is_two_runs]
  have side : ∀ s, conjBy (APFSib.K2OnTheOccupant.runNum (sideRuns s)) = (4 : ℂ) • conjBy (sideM s) := fun s => by
    refine LinearMap.ext fun X => ?_
    rw [a_side_is_two_runs, LinearMap.smul_apply, conjBy_apply, conjBy_apply, conjTranspose_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    simp; norm_num
  have sq : relayMᴴ * relayM = (2 : ℂ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [relayM, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨⟨relay, fun Z => ?_⟩, ⟨fun s => ?_, fun Z => ?_⟩, fun Z => ?_, fun N L E => every_event_is_completely_positive N L E⟩
  · rw [relay, LinearMap.smul_apply, conjBy_apply, trace_smul, trace_mul_comm, ← Matrix.mul_assoc, sq, Matrix.smul_mul, Matrix.one_mul, trace_smul]
    simp
  · rw [actOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, side, smul_smul]
    have : (((1 / ((1 : ℕ) * (2 : ℕ) ^ 2) : ℝ)) : ℂ) * 4 = 1 := by push_cast; norm_num
    rw [this, one_smul]
  · rw [actOf, List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil, add_zero, side, side, ← smul_add, smul_smul]
    have : (((1 / ((1 : ℕ) * (2 : ℕ) ^ 2) : ℝ)) : ℂ) * 4 = 1 := by push_cast; norm_num
    rw [this, one_smul, LinearMap.add_apply, conjBy_apply, conjBy_apply]
    simp [sideM, ix, Matrix.trace, Matrix.single, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [actOf, the_common_knock_is_one_run, conjBy_apply, smul_smul]

/-- **12. The older K5 end, on two held rings.** Its clauses for these maps are the new K5's, for every event. What it took from the grid is said here of a member of
two rings: how its number goes under the turn, that the turn goes round three axes and is then back, that its ray alone tells it and a size over all of it is not
seen, and that three questions settle it. -/
theorem the_older_K5_end_on_two_held_rings (e : ℝ) (he : 0 < e) (T : Outs 2 → List (Hold 2)) (hT : ∀ o, Tests (T o) o) :
    -- the moves are the occupant's own runs, merged
    (APFSib.K2OnTheOccupant.runNum relayRuns = relayM ∧ (∀ s, APFSib.K2OnTheOccupant.runNum (sideRuns s) = (2 : ℂ) • sideM s) ∧
      APFSib.K2OnTheOccupant.runNum bothKnocked = Complex.I • 1) ∧
    -- what they do to what a family holds, by its rank-one matrix
    (∀ (S : Branch 2) (P : List (Outs 2)), ray (endsAfter S P) = APFSib.K2OnTheOccupant.runNum S * ray P * (APFSib.K2OnTheOccupant.runNum S)ᴴ) ∧
    -- as events they keep every trace, and every event is positive beside every reference
    ((∀ Z, (actOf 2 1 [relayRuns] Z).trace = Z.trace) ∧ (∀ Z, (actOf 1 2 [sideRuns true, sideRuns false] Z).trace = Z.trace) ∧
      (∀ Z, actOf 1 1 [bothKnocked] Z = Z) ∧ ∀ (N L : ℕ) (E : Event 2), CompletelyPositive (actOf N L E)) ∧
    -- three axes, and then back
    ((∀ k, ract (axisRun k) = axisM k) ∧
      (relayMᴴ * axisM 0 * relayM = (2 : ℂ) • axisM 1 ∧ relayMᴴ * axisM 1 * relayM = (2 : ℂ) • axisM 2 ∧ relayMᴴ * axisM 2 * relayM = (2 : ℂ) • axisM 0) ∧
      ∀ j k, j ≠ k → axisM j * axisM k = -(axisM k * axisM j)) ∧
    -- a family is told by its ray, up to a size
    (∀ (P P' : List (Outs 2)) (c : ℝ), 0 < c → ray P' = (c : ℂ) • ray P → ∀ L S, shareAt e T L P' S = shareAt e T L P S) ∧
    -- and nothing more than its readings along the three
    ∀ P P' : Prep 2, (∀ k, shareAt e T 1 P.1 [axisRun k] = shareAt e T 1 P'.1 [axisRun k]) ↔
      ∀ L (S : List (List (RMove 2))), shareAt e T L P.1 S = shareAt e T L P'.1 S :=
  ⟨⟨the_relay_is_two_runs, a_side_is_two_runs, the_common_knock_is_one_run⟩, ray_after,
    ⟨the_moves_are_events.1.2, the_moves_are_events.2.1.2, the_moves_are_events.2.2.1, fun N L E => (the_moves_are_events.2.2.2 N L E).2⟩,
    ⟨axis_is_one_run, the_turn_goes_round_the_axes, the_axes_are_unlike⟩, fun P P' c hc h L S => told_by_its_ray e T hT P P' c hc h L S,
    fun P P' => three_questions_settle_it e he T hT P P'⟩

end APFBuilder.Derived658
