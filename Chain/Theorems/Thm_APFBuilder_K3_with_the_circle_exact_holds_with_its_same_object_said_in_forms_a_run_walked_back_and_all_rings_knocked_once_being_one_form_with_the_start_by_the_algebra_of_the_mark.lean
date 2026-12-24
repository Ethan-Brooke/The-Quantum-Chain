/-
name: APFBuilder_K3_with_the_circle_exact_holds_with_its_same_object_said_in_forms_a_run_walked_back_and_all_rings_knocked_once_being_one_form_with_the_start_by_the_algebra_of_the_mark
title: K3 with the circle exact holds with its same object said in forms, a run walked back and all rings knocked once being one form with the start by the algebra of the mark
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, B01 for merged families, for K1 and for K3 (Closet builder/667), 23 December 2026. Research, carried under record 196. Definitions are placed apart from theorems.
status: PROVED (standard axioms or fewer).
statement: in words.
 K3_in_forms, K3_first_part_in_forms, a_run_walked_back_is_the_same_form, a_common_knock_of_all_the_rings_is_the_same_form, a_loop_is_one_closed_run_in_forms, what_reads_alike_is_one_form.
note: The capacity is not needed in it. B01 stays installed, and in the count until the Auditor and the author say otherwise. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TheFormOfAStateOfHeldRingsDrawnInMarksWithASideLeftOpenBesideEachOutputReadAgainstRing0
import Theorems.Thm_APFBuilder_Drawn_in_marks_with_a_side_left_open_beside_each_reading_two_states_with_no_record_kept_are_one_object_by_B01_exactly_when_the_algebra_makes_their_forms_one

set_option autoImplicit false

namespace APFBuilder.K3InForms

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFBuilder.AnyRule APFBuilder.StatesAsForms LawsOfForm

/-- what reads alike is one form -/
theorem what_reads_alike_is_one_form {n : ℕ} {a b : Outs (n + 1)} (h : readAgainst a = readAgainst b) : Algebra (formOf a) (formOf b) :=
  LawsOfForm.Proof.complete fun r => by rw [Bool.eq_iff_iff, the_form_reads, the_form_reads, h]

section

open APFSib.K3OnTheOccupant

variable [ru : AfterARecord]

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ}

/-- **1. Go by a run and walk it back, either way about: it is the same object again, and no record was kept.** -/
theorem a_run_walked_back_is_the_same_form (m : Made) (w : List (RMove n)) (x : StM m n) (hx : x.2 = ∅) :
    ∀ l ∈ [w ++ rwalkBack w, rwalkBack w ++ w], ∃ y : StM m n, Executes (stepAny m) (after (holdsOf l) (Word.nil n)) x y ∧ y.2 = ∅ ∧
      drawn (after (holdsOf l) (Word.nil n)) = ∅ ∧ Algebra (formOf (m.outs n y.1)) (formOf (m.outs n x.1)) := by
  intro l hl
  have h : ract l = 1 := by
    have u := ract_unitary w
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · rw [ract_app, ract_back]; exact mul_eq_one_comm.1 u
    · rw [ract_app, ract_back]; exact u
  obtain ⟨z, h1, h2, h3⟩ := AnyRule.holds_run m (holdsOf l) x hx
  refine ⟨z, h3 _ z rfl, h1, by rw [after_draws]; rfl, what_reads_alike_is_one_form ?_⟩
  rw [h2]; apply phases_tell_all; rw [a_run_does_what_its_matrix_does, h, one_mulVec]

end

section

open APFSib.K3OnTheOccupant

variable [ru : AfterARecord]

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ} (m : Made) (e : NNReal) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

omit ru in
/-- **A common knock of all the rings, ring 0 with them, leaves the form as it is.** -/
theorem a_common_knock_of_all_the_rings_is_the_same_form (k : ℕ) (x y : StM m n)
    (h : m.outs n y.1 = cknock^[k] (m.outs n x.1)) : Algebra (formOf (m.outs n y.1)) (formOf (m.outs n x.1)) :=
  what_reads_alike_is_one_form (by rw [h, reading_after_any_common_knocks])

include hT in
/-- **K3's clauses, together, on the rebuilt occupant.** Held rings made of anything, two or more read against ring 0; `e`
the least cost; any choice of a test for each reading. The circle is read to any fineness, as a closure. -/
theorem K3_first_part_in_forms (he : 0 < e) (hn : 2 ≤ n) :
    -- 14. the loops: a family that its walk back undoes, to every completed score; a run walked back is the same object, for nothing
    ((∀ L S, IsLoop (e : ℝ) T L S ↔ LoopNum L S) ∧
      (∀ (w : List (RMove n)) (x : StM m n), x.2 = ∅ → ∀ l ∈ [w ++ rwalkBack w, rwalkBack w ++ w], ∃ y : StM m n,
        Executes (stepAny m) (after (holdsOf l) (Word.nil n)) x y ∧ y.2 = ∅ ∧ drawn (after (holdsOf l) (Word.nil n)) = ∅ ∧
          Algebra (formOf (m.outs n y.1)) (formOf (m.outs n x.1))) ∧
      (∀ Un : Mt n, Un ∈ LoopTurns n ↔ ∃ V ∈ loopGroup n, (V : Mt n) = Un) ∧ ∀ A B : loopGroup n, ∃! D : loopGroup n, D * A = B) ∧
    -- 15. walking back is the ledger adjoint and the inverse; loops keep the ledger form; and the form is positive
    ((∀ L S, LoopNum (n := n) L S → turnOf L (back S) = (turnOf L S)ᴴ ∧ turnOf L (back S) * turnOf L S = 1 ∧
        turnOf L S * turnOf L (back S) = 1 ∧ (∀ x y, twoEnded (turnOf L S *ᵥ x) (turnOf L S *ᵥ y) 1 = twoEnded x y 1) ∧
        ∀ x y, twoEnded (turnOf L S *ᵥ x) y 1 = twoEnded x (turnOf L (back S) *ᵥ y) 1) ∧
      ∀ x : Fin n → ℂ, x ≠ 0 → 0 < twoEnded x x 1) ∧
    -- 13. the carrier of one ring is its first jet: the signed count, and its rate of change, which is the count after a knock
    (∀ r : Fin n,
      (∀ P : List (Outs n), signedCount r (P.map cknock) = shown (Complex.I * famNum P r) ∧
        HasDerivAt (fun t : ℝ => shown (Complex.exp (t * Complex.I) * famNum P r)) (signedCount r (P.map cknock)) 0 ∧
        shown (Complex.exp ((0 : ℝ) * Complex.I) * famNum P r) = signedCount r P) ∧
      (∀ P Q : List (Outs n), famNum P r = famNum Q r ↔
        signedCount r P = signedCount r Q ∧ signedCount r (P.map cknock) = signedCount r (Q.map cknock)) ∧
      (∀ f : ℂ →ₗ[ℝ] ℝ, ∃ x : ℂ, x ≠ 0 ∧ f x = 0) ∧
      ∃ p q : Outs n, signedCount r [p] = signedCount r [q] ∧ signedCount r ([p].map cknock) ≠ signedCount r ([q].map cknock)) ∧
    -- 13. recombination: whatever turn of one ring against the others a loop makes, but none, some later question sees it
    (∀ (r : Fin n) (z : ℂ), z ≠ 1 → ∀ L S, LoopNum L S → turnOf L S = turnOne r z → ∃ (P : List (Outs n)) (q : List (RMove n)),
      shareAt (e : ℝ) T 1 (endsAfter S P) [q] ≠ shareAt (e : ℝ) T 1 P [q]) ∧
    -- 16. the loops act on the pairs, and faithfully: two act alike exactly when no completed score tells them apart
    ((∀ (S : List (List (RMove n))) (P : List (Outs n)), famNum (endsAfter S P) = runNum S *ᵥ famNum P) ∧
      ∀ (L L' : ℕ) (S S' : List (List (RMove n))), 1 ≤ L → 1 ≤ L' →
        (turnOf L S = turnOf L' S' ↔ StrongEq (e : ℝ) T (copies L' S) (copies L S'))) ∧
    -- 17. the image: one ring's turns close to the whole circle, which is all that keeps the pair's size and way round;
    -- the loops of the whole context close to all the unitary turns
    ((∀ r : Fin n, closure {z | SectorTurn r z} = Metric.sphere (0 : ℂ) 1 ∧ closure {z | turnOne r z ∈ LoopTurns n} = Metric.sphere (0 : ℂ) 1) ∧
      (∀ A : ℂ →ₗ[ℝ] ℂ, (∀ x, ‖A x‖ = ‖x‖) → (∃ u : ℂ, ‖u‖ = 1 ∧ ∀ x, A x = u * x) ∨ ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ x, A x = u * star x) ∧
      closure (LoopTurns n) = {Un : Mt n | Unᴴ * Un = 1} ∧ ∀ k, 1 ≤ k → ((3 + 4 * Complex.I) / 5 : ℂ) ^ k ≠ 1) ∧
    -- 18. connected: the closures are joined by paths, and the loops themselves by steps as small as wanted
    ((∀ r : Fin n, IsPathConnected (closure {z | SectorTurn r z})) ∧ IsPathConnected (closure (LoopTurns n)) ∧
      ∀ Un ∈ LoopTurns n, ∀ d : ℝ, 0 < d → ∃ (N : ℕ) (c : ℕ → Mt n), c 0 = 1 ∧ c N = Un ∧ (∀ k, c k ∈ LoopTurns n) ∧
        ∀ k, k < N → ∀ i j, ‖c (k + 1) i j - c k i j‖ < d) ∧
    -- 19. one orientation: carried by any loop from ring to ring, a turn keeps its way round
    (∀ (r s : Fin n) (L : ℕ) (S : List (List (RMove n))), LoopNum L S → ∀ c : ℂ, turnOf L S *ᵥ Pi.single r 1 = c • Pi.single s 1 →
      ∀ z, turnOf L S * turnOne r z * turnOf L (back S) = turnOne s z) ∧
    -- 20. naturality: a common turn goes through every family, and a common knock through every closed process that respects merging
    ((∀ (z : ℂ) (L : ℕ) (Z : List (List (RMove n))), turnOf L Z = z • 1 → 1 ≤ L → ∀ S, StrongEq (e : ℝ) T (then_ Z S) (then_ S Z)) ∧
      (∀ H : Hold (n + 1), RespectsMerging H → ∀ o : Outs (n + 1),
        readAgainst (H.act (place (cknock (readAgainst o)))) = cknock (readAgainst (H.act o)))) ∧
    -- 21. the single knocks and exchanges generate the whole readout, which is one block of complex matrices
    (Algebra.adjoin ℝ (Set.range (rmat (n := n))) = ⊤ ∧ Function.Surjective (mat n) ∧ ∀ X, mat n X = 0 ↔ X ∈ nullCont (e : ℝ) T) ∧
    -- 22, 23. the common knock is in the readout, central, squares to minus one, its walk back is minus it, and the readout is closed under it
    (∃ j : List (RMove n), (∀ o, doneTo (holdsOf j) o = cknock o) ∧ mat n (run j) = Complex.I • 1 ∧
      (∀ X, run j * X - X * run j ∈ nullCont (e : ℝ) T) ∧ (run j * run j + 1 ∈ nullCont (e : ℝ) T) ∧
      ((walkBack n (run j)).unop + run j ∈ nullCont (e : ℝ) T) ∧ ∀ X, mat n (run j * X) = Complex.I • mat n X) ∧
    -- 24. no question sees a common turn, though a two-ended score tells it from doing nothing; and a common knock of all the
    -- rings, ring 0 with them, leaves the object itself
    ((∀ (z : ℂ) (L : ℕ) (S : List (List (RMove n))), LoopNum L S → turnOf L S = z • 1 →
        (∀ N : ℕ, 1 ≤ N → ∀ P : List (Outs n), famNum P ≠ 0 → ∀ Q, shareAt (e : ℝ) T N (endsAfter S P) Q = shareAt (e : ℝ) T N P Q) ∧
          (z ≠ 1 → ∃ o p, runScore (e : ℝ) T [o] S [p] ≠ runScore (e : ℝ) T [o] (reference n L) [p])) ∧
      ∀ (k : ℕ) (x y : StM m n), x.2 = ∅ → y.2 = ∅ → m.outs n y.1 = cknock^[k] (m.outs n x.1) →
        Algebra (formOf (m.outs n y.1)) (formOf (m.outs n x.1))) := by
  have en : (0 : ℝ) < e := by exact_mod_cast he
  have h1 : 1 ≤ n := le_trans one_le_two hn
  have cl := the_loops_close_to_all_unitary_turns (n := n) h1
  obtain ⟨j, j1, j2, j3, j4, j5, j6, _, _⟩ := the_quarter_turn_descends (e : ℝ) en T hT
  refine ⟨⟨loop_iff _ en T hT, fun w x hx => a_run_walked_back_is_the_same_form m w x hx, fun Un => ?_, any_two_loops_differ_by_one⟩,
    ⟨a_loop_keeps_the_ledger_form, the_ledger_form_is_positive⟩, the_first_jet_of_a_ring,
    fun r z hz L S hS h => a_later_test_sees_every_turn_of_one_ring hn _ en T hT r z hz L S hS h,
    ⟨endsAfter_num, loops_turn_alike_exactly_when_no_score_tells _ en T hT⟩,
    ⟨fun r => ⟨(the_circle_of_one_ring r).1, (one_ring_turned_against_the_others r).2⟩, what_keeps_the_size_of_the_pair, cl, the_gate_never_comes_back⟩,
    ⟨fun r => (the_circle_of_one_ring r).2, by rw [cl]; exact all_unitary_turns_are_joined h1, loops_are_joined_by_steps_as_small_as_wanted h1⟩,
    fun r s L S h c hc z => a_turn_carried_to_another_ring_keeps_its_way_round r s L S h c hc z,
    ⟨fun z L Z hz hL S => a_common_turn_goes_through_every_family e T hT he z L Z hz hL S, fun H hH => (every_closed_process_keeps_the_way_round hn H hH).1⟩,
    ⟨the_moves_generate, mat_onto, (the_closed_readout_quotient _ en T hT).2.1⟩, ⟨j, j1, j2, j3, j4, j5, j6⟩,
    ⟨fun z L S hS hz => no_question_sees_a_common_turn h1 _ en T hT z L S hS hz,
      fun k x y hx hy h => a_common_knock_of_all_the_rings_is_the_same_form m k x y h⟩⟩
  constructor
  · rintro ⟨L, S, h, rfl⟩
    exact ⟨⟨turnOf L S, mem_unitaryGroup_iff'.2 (turnOf_unitary L S h)⟩, ⟨L, S, h, rfl⟩, rfl⟩
  · rintro ⟨V, ⟨L, S, h, hV⟩, rfl⟩; exact ⟨L, S, h, hV.symm⟩

end

section

open APFSib.K3OnTheOccupant

variable [ru : AfterARecord]

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ}

/-- **1. A loop is one closed run.** Hold what is prepared once for each member, side by side in one context. There is one run
of that context, the same for every preparation, that keeps no record and whose ends, read as one family, are the loop's: its
reference times the turn. Walk that one run back and the ends are those of the loop walked back. And there and back, either
way about, is the very same object. So nothing is merged in the doing of a loop. Only its reading is merged. -/
theorem a_loop_is_one_closed_run_in_forms (m : Made) (L : ℕ) (S : List (List (RMove n))) (h : LoopNum L S) :
    ∃ W : List (RMove (rings n S.length)),
      (∀ p : Outs n, members S.length (doneTo (holdsOf W) (many p S.length)) = endsAfter S [p] ∧
        famNum (members S.length (doneTo (holdsOf W) (many p S.length))) = (L : ℝ) • (turnOf L S *ᵥ phases p)) ∧
      (∀ p : Outs n, members S.length (doneTo (holdsOf (rwalkBack W)) (many p S.length)) = endsAfter (back S) [p] ∧
        famNum (members S.length (doneTo (holdsOf (rwalkBack W)) (many p S.length))) = (L : ℝ) • ((turnOf L S)ᴴ *ᵥ phases p)) ∧
      ∀ x : StM m (rings n S.length), x.2 = ∅ → ∀ l ∈ [W ++ rwalkBack W, rwalkBack W ++ W], ∃ y : StM m (rings n S.length),
        Executes (stepAny m) (after (holdsOf l) (Word.nil _)) x y ∧ y.2 = ∅ ∧ drawn (after (holdsOf l) (Word.nil (rings n S.length))) = ∅ ∧
          Algebra (formOf (m.outs _ y.1)) (formOf (m.outs _ x.1)) := by
  have l0 : (L : ℝ) ≠ 0 := by have := h.1; exact_mod_cast (show L ≠ 0 by omega)
  obtain ⟨W, hW⟩ := holds_are_a_run (sideRuns holdsOf S)
  have zip : ∀ (f : List (RMove n) → List (Hold n)) (S : List (List (RMove n))) (p : Outs n),
      List.zipWith (fun w p => doneTo (f w) p) S (List.replicate S.length p) = S.map fun w => doneTo (f w) p := by
    intro f S p
    induction S with
    | nil => rfl
    | cons w S ih => simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, List.map_cons, ih]
  have ends1 : ∀ p : Outs n, members S.length (doneTo (holdsOf W) (many p S.length)) = endsAfter S [p] := by
    intro p
    rw [hW, side_runs_members, members_many, zip]
    exact (one_each S _).symm
  have bk : ∀ q, doneTo (holdsOf (rwalkBack W)) q = doneTo (sideRuns (fun w => holdsOf (rwalkBack w)) S) q := by
    intro q
    have r : doneTo (sideRuns holdsOf S) (doneTo (sideRuns (fun w => holdsOf (rwalkBack w)) S) q) = q := by
      apply members_tell_all
      rw [side_runs_members, side_runs_members]
      have len : (members S.length q).length = S.length := by
        have : ∀ (k : ℕ) (q : Outs (rings n k)), (members k q).length = k := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ k ih => intro q; simp [members, ih]
        exact this _ _
      exact each_walked_back_and_done S _ len
    rw [← hW] at r
    calc doneTo (holdsOf (rwalkBack W)) q = doneTo (holdsOf (rwalkBack W)) (doneTo (holdsOf W) (doneTo (sideRuns (fun w => holdsOf (rwalkBack w)) S) q)) := by rw [r]
      _ = _ := (walk_back_undoes W _).1
  have ends2 : ∀ p : Outs n, members S.length (doneTo (holdsOf (rwalkBack W)) (many p S.length)) = endsAfter (back S) [p] := by
    intro p
    rw [bk, side_runs_members, members_many, zip]
    rw [endsAfter, back, List.flatMap_map]; exact (one_each S _).symm
  have one : ∀ p : Outs n, famNum [p] = phases p := fun p => by simp [famNum]
  refine ⟨W, fun p => ⟨ends1 p, ?_⟩, fun p => ⟨ends2 p, ?_⟩, fun x hx => a_run_walked_back_is_the_same_form m W x hx⟩
  · rw [ends1, endsAfter_num, one, turnOf, smul_mulVec, smul_smul, mul_inv_cancel₀ l0, one_smul]
  · rw [ends2, endsAfter_num, one, back, runNum_back, turnOf, conjTranspose_smul, star_trivial, smul_mulVec, smul_smul, mul_inv_cancel₀ l0, one_smul]

end

section

open APFSib.K3OnTheOccupant

variable [ru : AfterARecord]

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun Filter

variable {n : ℕ} (m : Made) (e : NNReal) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

include hT in
/-- **K3 on the rebuilt occupant, with the circle exact.** All that `K3_first_part_in_forms` says, and these besides. -/
theorem K3_in_forms (he : 0 < e) (hn : 2 ≤ n) :
    type_of% (K3_first_part_in_forms m e T hT he hn) ∧
    -- 16 to 18, exactly. A turn's table is read off completed scores. A family of loops settles when its table does. The settled
    -- families that keep a ring to itself, those being nothing that leave every signed count of the ring where it began, are `SO(2)`;
    -- and all the settled families, told apart by where their completed scores settle, are the unitary group
    ((∀ (L : ℕ) (S : List (List (RMove n))) (o p : Outs n), table n (turnOf L S) o p = runScore (e : ℝ) T [o] S [p] / (e * L)) ∧
      (∀ r : Fin n, Nonempty ((SettledAlone r ⧸ (ringSettledAt r).ker) ≃* Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
        ∀ s : SettledAlone r, s ∈ (ringSettledAt r).ker ↔
          ∀ P : List (Outs n), Tendsto (fun k => shown ((doing s.1.1 k *ᵥ famNum P) r)) atTop (nhds (signedCount r P))) ∧
      Nonempty ((Settled n ⧸ (settledAt n).ker) ≃* Matrix.unitaryGroup (Fin n) ℂ) ∧
      ∀ s t : Settled n, settledAt n s = settledAt n t ↔
        ∀ o p : Outs n, Tendsto (fun k => table n (doing s.1 k) o p - table n (doing t.1 k) o p) atTop (nhds 0)) ∧
    -- 16 to 18 again, for the loops that turn one ring and leave the others. Their settled families are `SO(2)` too, and what is
    -- counted as nothing is just what no completed score of the whole context sees, so the action on the one ring is faithful
    (∀ r : Fin n, Nonempty ((SettledOne r ⧸ (oneSettledAt r).ker) ≃* Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
      (∀ s : SettledOne r, ((settledAt n s.1 : Matrix.unitaryGroup (Fin n) ℂ) : Mt n) = turnOne r (oneSettledAt r s : ℂ)) ∧
      ∀ s : SettledOne r, s ∈ (oneSettledAt r).ker ↔
        ∀ o p : Outs n, Tendsto (fun k => table n (doing s.1.1 k) o p - table n 1 o p) atTop (nhds 0)) ∧
    -- how fine, and what it takes: at most `2 N²` runs for `2 / N`; and never less than the root of two over the number of runs
    ((∀ u : ℂ, ‖u‖ = 1 → ∀ N : ℕ, 1 ≤ N → ∃ (L : ℕ) (S : List (List (RMove n))) (z : ℂ), LoopNum L S ∧ turnOf L S = z • 1 ∧
        ‖z - u‖ ≤ 2 / N ∧ S.length ≤ 2 * N ^ 2 ∧ L ≤ 2 * N ^ 2 ∧ ∀ w ∈ S, ∃ k : ℕ, ract w = Complex.I ^ k • 1) ∧
      ∀ (r : Fin n) (L : ℕ) (S : List (List (RMove n))), LoopNum L S → ∀ z : ℂ, turnOf L S *ᵥ Pi.single r 1 = z • Pi.single r 1 →
        L ≤ S.length ∧ (z ≠ 1 → 2 / (L : ℝ) ≤ ‖z - 1‖ ^ 2 ∧ 2 / (S.length : ℝ) ≤ ‖z - 1‖ ^ 2)) ∧
    -- 14: a loop is one closed run of a context with rings for each member, and there and back is the same object, for nothing
    (∀ (L : ℕ) (S : List (List (RMove n))), LoopNum L S → ∃ W : List (RMove (rings n S.length)),
      (∀ p : Outs n, members S.length (doneTo (holdsOf W) (many p S.length)) = endsAfter S [p] ∧
        famNum (members S.length (doneTo (holdsOf W) (many p S.length))) = (L : ℝ) • (turnOf L S *ᵥ phases p)) ∧
      (∀ p : Outs n, members S.length (doneTo (holdsOf (rwalkBack W)) (many p S.length)) = endsAfter (back S) [p] ∧
        famNum (members S.length (doneTo (holdsOf (rwalkBack W)) (many p S.length))) = (L : ℝ) • ((turnOf L S)ᴴ *ᵥ phases p)) ∧
      ∀ x : StM m (rings n S.length), x.2 = ∅ → ∀ l ∈ [W ++ rwalkBack W, rwalkBack W ++ W], ∃ y : StM m (rings n S.length),
        Executes (stepAny m) (after (holdsOf l) (Word.nil _)) x y ∧ y.2 = ∅ ∧ drawn (after (holdsOf l) (Word.nil (rings n S.length))) = ∅ ∧
          Algebra (formOf (m.outs _ y.1)) (formOf (m.outs _ x.1))) ∧
    -- 13: the rate of change along the loops themselves is the count after a knock, and two families stand at nought with opposite rates
    (∀ r : Fin n, (∀ k : ℕ, CommonTurn n (((k : ℂ) + Complex.I) ^ 2 / ((k : ℂ) ^ 2 + 1))) ∧
      (∀ P : List (Outs n), Tendsto (fun k : ℕ => (k / 2 : ℝ) *
        (shown (((k : ℂ) + Complex.I) ^ 2 / ((k : ℂ) ^ 2 + 1) * famNum P r) - signedCount r P)) atTop (nhds (signedCount r (P.map cknock)))) ∧
      ∃ P Q : List (Outs n), signedCount r P = 0 ∧ signedCount r Q = 0 ∧ signedCount r (P.map cknock) = -2 ∧ signedCount r (Q.map cknock) = 2) ∧
    -- 24: with ring 0 turned by `z₀` and the rings read by `z`, no completed score of any kind sees it exactly when they are one turn
    ∀ (L₀ L : ℕ), 1 ≤ L₀ → 1 ≤ L → ∀ z₀ z : ℂ, ‖z₀‖ = 1 → ‖z‖ = 1 → ∀ A B : List ℕ, knockNum A = L₀ * z₀ → knockNum B = L * z →
      ((∀ (P : List (Outs (n + 1))) (E : List (Outs n)) (S : List (List (RMove n))),
        runScore (e : ℝ) T E S ((bothTurned A B P).map readAgainst) = runScore (e : ℝ) T E S (times (L₀ * L) (P.map readAgainst))) ↔ z = z₀) := by
  have en : (0 : ℝ) < e := by exact_mod_cast he
  have h1 : 1 ≤ n := le_trans one_le_two hn
  exact ⟨K3_first_part_in_forms m e T hT he hn,
    ⟨the_table_is_read_off_completed_scores _ en T hT,
      fun r => ⟨⟨the_effective_group_of_a_ring_is_SO2 r⟩, no_turn_exactly_when_every_signed_count_settles_where_it_began r⟩,
      ⟨the_effective_group_is_the_unitary_group h1⟩, settled_alike_exactly_when_scored_alike⟩,
    fun r => ⟨⟨the_effective_group_of_a_ring_turned_alone_is_SO2 r⟩, settled_one r, the_action_on_the_one_ring_is_faithful r⟩,
    ⟨every_turn_is_had_as_near_as_two_over_N, no_family_turns_a_ring_by_less⟩, a_loop_is_one_closed_run_in_forms m, the_rate_along_the_loops,
    fun L₀ L a b z₀ z c d A B f g => what_no_completed_score_sees_is_the_common_turn h1 _ en T hT L₀ L a b z₀ z c d A B f g⟩

end

end APFBuilder.K3InForms
