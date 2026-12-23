/-
name: APFSib_K3_on_the_rebuilt_occupant_its_clauses_together_on_the_fragment_of_K1_and_K2_with_the_circle_read_to_any_fineness_as_a_closure
title: K3 on the rebuilt occupant: its clauses together, on the fragment of K1 and K2, with the circle read to any fineness, as a closure
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K3 on the rebuilt occupant, Closet 20b1b7c8e, 22 December 2026, on the author's word to him of 10:54, "K2 is discharged. Let's roll on
 k3!"; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 K3_on_the_rebuilt_occupant joins Paper 5's clauses 13 to 24 (Supplement v7.33, lines 3049 to 3057 and section Q4A) on held rings made of anything,
 two or more read against ring 0, with e above nought and any choice of a test for each reading.
 14. The loops are the families their walk back undoes; a run walked back is the same object; the loops are a group.
 15. Walking back is the ledger adjoint and the inverse, and the form is positive.
 13. A ring's carrier is its first jet; and whatever turn of one ring against the others a loop makes, but none, a later question sees.
 16. Two loops act alike exactly when no completed score tells them apart.
 17, 18. One ring's turns close to the circle, the loops close to all the unitary turns, and both closures are joined.
 19, 20. A turn carried from ring to ring keeps its way round; common turns go through every family, and the common knock through every closed process.
 21 to 23. The moves generate one block of complex matrices, and the common knock is central in it and squares to minus one.
 24. No question sees a common turn, and a common knock of all the rings, ring 0 with them, leaves the object itself.
 what_merging_does_and_what_is_never_exact: a single run gives four common turns only, and no loop makes an eighth turn exactly.
note: Offered to the Auditor and to the author. That a merged family is one family with no record of its members is record 252. That the continuous clauses are read "to any fineness, in a large enough region" is his ruling of 26 November. The rebuilt occupant only. The bound name of a matrix is written Un, as the gate asks. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_one_rings_signed_count_and_its_rate_of_change_settle_its_number_loops_turn_it_through_the_circle_to_any_fineness_and_a_later_test_sees_every_such_turn
import Definitions.Def_APFSib_TheSignedCountOfOneRingWhatItsFirstOutputShowsTheTurnOfOneRingAndOneRingTurnedAgainstTheOthers

set_option autoImplicit false

namespace APFSib.K3OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ} (m : Made) (e : NNReal) (C : ℕ → NNReal) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

include hT in
/-- **A common turn goes through every family.** To do it first or last is one to every completed score. -/
theorem a_common_turn_goes_through_every_family (he : 0 < e) (z : ℂ) (L : ℕ) (Z : List (List (RMove n))) (hz : turnOf L Z = z • 1)
    (hL : 1 ≤ L) (S : List (List (RMove n))) : StrongEq (e : ℝ) T (then_ Z S) (then_ S Z) := by
  have en : (0 : ℝ) < e := by exact_mod_cast he
  have l0 : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have num : runNum Z = ((L : ℂ) * z) • 1 := by
    have := congrArg ((L : ℝ) • ·) hz
    simp only [turnOf, smul_smul, mul_inv_cancel₀ l0, one_smul] at this
    rw [this]; ext a b; simp [Matrix.smul_apply]; ring
  rw [(strongly_equivalent_exactly_when_scored_alike _ en T hT _ _).2, then_num, then_num, num]; simp

/-- **A common knock of all the rings, ring 0 with them, leaves the object itself.** -/
theorem a_common_knock_of_all_the_rings_is_the_same_object (k : ℕ) (x y : StM m n) (hx : x.2 = ∅) (hy : y.2 = ∅)
    (h : m.outs n y.1 = cknock^[k] (m.outs n x.1)) : APFB01.physicalClass (CtM m e C n) y = APFB01.physicalClass (CtM m e C n) x :=
  what_reads_alike_is_one_object m e C y x hy hx (by rw [h, reading_after_any_common_knocks])

include hT in
/-- **K3's clauses, together, on the rebuilt occupant.** Held rings made of anything, two or more read against ring 0; `e`
the least cost; any choice of a test for each reading. The circle is read to any fineness, as a closure. -/
theorem K3_on_the_rebuilt_occupant (he : 0 < e) (hn : 2 ≤ n) :
    -- 14. the loops: a family that its walk back undoes, to every completed score; a run walked back is the same object, for nothing
    ((∀ L S, IsLoop (e : ℝ) T L S ↔ LoopNum L S) ∧
      (∀ (w : List (RMove n)) (x : StM m n), x.2 = ∅ → ∀ l ∈ [w ++ rwalkBack w, rwalkBack w ++ w], ∃ y : StM m n,
        Executes (stepM m) (after (holdsOf l) (Word.nil n)) x y ∧ y.2 = ∅ ∧ drawn (after (holdsOf l) (Word.nil n)) = ∅ ∧
          APFB01.physicalClass (CtM m e C n) y = APFB01.physicalClass (CtM m e C n) x) ∧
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
        APFB01.physicalClass (CtM m e C n) y = APFB01.physicalClass (CtM m e C n) x) := by
  have en : (0 : ℝ) < e := by exact_mod_cast he
  have h1 : 1 ≤ n := le_trans one_le_two hn
  have cl := the_loops_close_to_all_unitary_turns (n := n) h1
  obtain ⟨j, j1, j2, j3, j4, j5, j6, _, _⟩ := the_quarter_turn_descends (e : ℝ) en T hT
  refine ⟨⟨loop_iff _ en T hT, fun w x hx => a_run_walked_back_is_the_same_object m e C w x hx, fun Un => ?_, any_two_loops_differ_by_one⟩,
    ⟨a_loop_keeps_the_ledger_form, the_ledger_form_is_positive⟩, the_first_jet_of_a_ring,
    fun r z hz L S hS h => a_later_test_sees_every_turn_of_one_ring hn _ en T hT r z hz L S hS h,
    ⟨endsAfter_num, loops_turn_alike_exactly_when_no_score_tells _ en T hT⟩,
    ⟨fun r => ⟨(the_circle_of_one_ring r).1, (one_ring_turned_against_the_others r).2⟩, what_keeps_the_size_of_the_pair, cl, the_gate_never_comes_back⟩,
    ⟨fun r => (the_circle_of_one_ring r).2, by rw [cl]; exact all_unitary_turns_are_joined h1, loops_are_joined_by_steps_as_small_as_wanted h1⟩,
    fun r s L S h c hc z => a_turn_carried_to_another_ring_keeps_its_way_round r s L S h c hc z,
    ⟨fun z L Z hz hL S => a_common_turn_goes_through_every_family e T hT he z L Z hz hL S, fun H hH => (every_closed_process_keeps_the_way_round hn H hH).1⟩,
    ⟨the_moves_generate, mat_onto, (the_closed_readout_quotient _ en T hT).2.1⟩, ⟨j, j1, j2, j3, j4, j5, j6⟩,
    ⟨fun z L S hS hz => no_question_sees_a_common_turn h1 _ en T hT z L S hS hz,
      fun k x y hx hy h => a_common_knock_of_all_the_rings_is_the_same_object m e C k x y hx hy h⟩⟩
  constructor
  · rintro ⟨L, S, h, rfl⟩
    exact ⟨⟨turnOf L S, mem_unitaryGroup_iff'.2 (turnOf_unitary L S h)⟩, ⟨L, S, h, rfl⟩, rfl⟩
  · rintro ⟨V, ⟨L, S, h, hV⟩, rfl⟩; exact ⟨L, S, h, hV.symm⟩

/-- **What merging does here.** A single run that turns every ring alike turns it by a whole number of quarters; and no loop,
merged or not, makes an eighth turn exactly. -/
theorem what_merging_does_and_what_is_never_exact (hn : 1 ≤ n) :
    (∀ (w : List (RMove n)) (z : ℂ), ract w = z • 1 → z ^ 4 = 1) ∧
      ∀ r : Fin n, ¬ SectorTurn r ((1 + Complex.I) / (Real.sqrt 2 : ℝ)) :=
  ⟨without_merging_there_are_only_four hn, fun r => (no_loop_makes_an_eighth_turn_exactly r).2⟩

end APFSib.K3OnTheOccupant
