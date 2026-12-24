/-
name: APFBuilder_The_field_and_the_circle_and_the_maps_of_the_older_K5_end_have_their_matching_statements_on_held_rings_and_the_end_on_one_drawing_is_a_case_of_the_end_on_one_number
title: The field and the circle and the maps of the older K5 end have their matching statements on held rings, and the end on one drawing is a case of the end on one number
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, older ends set against the new K1 to K5 (Closet builder/657), 23 December 2026. Research, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 one_drawing_from_one_number, one_number_one_answer, the_field_in_step, every_turn_is_approached, every_whole_map_is_an_event, the_older_K5s_maps.
note: It matches content and does not carry the older statements word for word. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TheMapsOfTheOlderK5EndInWholeNumbers

set_option autoImplicit false

namespace APFBuilder.Covered657

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K3OnTheOccupant APFSib.K5OnTheOccupant

open APFOriented APFOccupant.AnyRings

variable {n : ℕ}

/-- **1. The end on one drawing is a case of the end on one number.** Same premises: two drawings that are one have one number. -/
theorem one_drawing_from_one_number {O ι : Type*}
    (keepsNoMemberRecord : APFSib.NoRepeats.SetFamily n → Prop) (obj : APFSib.NoRepeats.SetFamily n → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hrec : ∀ k F F', keepsNoMemberRecord F → keepsNoMemberRecord F' →
      omult oppN (APFSib.NoRepeats.setDrawing F) = omult oppN (APFSib.NoRepeats.setDrawing F') → ρ k (obj F) = ρ k (obj F'))
    (F F' : APFSib.NoRepeats.SetFamily n) (hf : keepsNoMemberRecord F) (hf' : keepsNoMemberRecord F')
    (h : APFSib.NoRepeats.setDrawing F = APFSib.NoRepeats.setDrawing F') : obj F = obj F' :=
  APFSib.NoRepeats.k3s_end_at_a_place_in_the_sentences_scope keepsNoMemberRecord obj ρ hB01 hrec F F' hf hf' (by rw [h])

/-- **2. Families of one number, on the rebuilt occupant.** Two families of preparations with one number answer every question of the fragment alike. That the
two are one object by B01, and that a family is an object, are not said. -/
theorem one_number_one_answer (e : ℝ) (he : 0 < e) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (P P' : List (Outs n)) (h : famNum P = famNum P')
    (L : ℕ) (S : List (List (RMove n))) : shareAt e T L P S = shareAt e T L P' S :=
  (a_question_descends e he T hT L S S (fun _ _ _ _ => rfl) P P' ((same_counts_iff_same_number _ _).2 h)).2.1

/-- **3. The field's end, at every point.** Whatever family stands at each point, one knock of all of it turns its number by a quarter, at every point at once.
A field has no more in it than its families, point by point. -/
theorem the_field_in_step {Pt : Type*} (F : Pt → List (Outs n)) (p : Pt) : famNum ((F p).map cknock) = Complex.I • famNum (F p) :=
  famNum_knocked (F p)

/-- **4. The circle's end, with no link supposed.** The common turns that loops of held rings make come as near as asked to every turn. -/
theorem every_turn_is_approached (u : ℂ) (hu : ‖u‖ = 1) (d : ℝ) (hd : 0 < d) : ∃ z, CommonTurn n z ∧ ‖z - u‖ < d :=
  common_turns_come_near_every_turn u hu d hd

/-- **5. Every map with whole Gaussian entries is an event of the fragment:** one branch of merged runs, measured against `N` branches of two. -/
theorem every_whole_map_is_an_event (M : Matrix (Fin n) (Fin n) GaussianInt) :
    ∃ S : Branch n, ∀ N : ℕ, actOf N 2 [S] = ((1 / N : ℝ) : ℂ) • conjBy (M.map GaussianInt.toComplex) := by
  obtain ⟨S, h⟩ := every_doubled_map_is_a_familys M
  refine ⟨S, fun N => ?_⟩
  have two : runNum S = (2 : ℂ) • M.map GaussianInt.toComplex := by rw [h]; ext i j; simp
  refine LinearMap.ext fun X => ?_
  simp only [actOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, LinearMap.smul_apply, conjBy_apply, two, conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  have : star (2 : ℂ) = 2 := by simp
  rw [this]; push_cast
  rcases eq_or_ne (N : ℂ) 0 with z | z
  · rw [z]; simp
  · field_simp

/-- **6. The older K5 end's maps are events of the fragment, on a member of two rings.** The relay, measured against two branches, keeps every trace, and
measured against one it doubles it, which is the older end's scale. Each keeps every positive joint readout positive, with every reference. -/
theorem the_older_K5s_maps :
    (∃ S : Branch 2, actOf 1 2 [S] = APFOne.Choi.conjL APFSib.Place.relayM ∧ CompletelyPositive (actOf 2 2 [S]) ∧
      ∀ Z : Matrix (Fin 2) (Fin 2) ℂ, (actOf 2 2 [S] Z).trace = Z.trace) ∧
    (∃ S : Branch 2, actOf 1 2 [S] = APFOne.Choi.conjL (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))) ∧
    ∀ s : Bool, ∃ S : Branch 2, actOf 1 2 [S] = APFSib.KFiveTarget.outcomes s := by
  have same : ∀ W : Matrix (Fin 2) (Fin 2) ℂ, conjBy W = APFOne.Choi.conjL W := fun W => LinearMap.ext fun X => rfl
  have r : (older none).map GaussianInt.toComplex = APFSib.Place.relayM := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [older, APFSib.Place.relayM, GaussianInt.toComplex_def']
  refine ⟨?_, ?_, fun s => ?_⟩
  · obtain ⟨S, h⟩ := every_whole_map_is_an_event (older none)
    refine ⟨S, by rw [h 1, r, same]; simp, (every_event_is_completely_positive 2 2 [S]).2, fun Z => ?_⟩
    rw [h 2, r, LinearMap.smul_apply, conjBy_apply, trace_smul, trace_mul_comm, ← Matrix.mul_assoc]
    have sq : APFSib.Place.relayMᴴ * APFSib.Place.relayM = (2 : ℂ) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [APFSib.Place.relayM, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [sq, Matrix.smul_mul, Matrix.one_mul, trace_smul]; simp
  · obtain ⟨S, h⟩ := every_whole_map_is_an_event (n := 2) ((⟨0, 1⟩ : GaussianInt) • 1)
    refine ⟨S, ?_⟩
    rw [h 1, ← same]
    have q : (((⟨0, 1⟩ : GaussianInt) • (1 : Matrix (Fin 2) (Fin 2) GaussianInt)).map GaussianInt.toComplex) = Complex.I • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [GaussianInt.toComplex_def']
    rw [q]; simp
  · obtain ⟨S, h⟩ := every_whole_map_is_an_event (older (some s))
    refine ⟨S, ?_⟩
    have q : (older (some s)).map GaussianInt.toComplex = APFSib.Place.sideM s := by
      ext i j; cases s <;> fin_cases i <;> fin_cases j <;> simp [older, APFSib.Place.sideM, APFSib.Place.ix, Matrix.single]
    rw [h 1, q, same]; simp [APFSib.KFiveTarget.outcomes]

end APFBuilder.Covered657
