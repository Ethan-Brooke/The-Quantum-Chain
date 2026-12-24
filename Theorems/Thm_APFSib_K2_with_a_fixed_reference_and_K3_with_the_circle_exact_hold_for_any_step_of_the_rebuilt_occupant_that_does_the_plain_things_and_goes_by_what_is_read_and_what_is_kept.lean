/-
name: APFSib_K2_with_a_fixed_reference_and_K3_with_the_circle_exact_hold_for_any_step_of_the_rebuilt_occupant_that_does_the_plain_things_and_goes_by_what_is_read_and_what_is_kept
title: K2 with a fixed reference and K3 with the circle exact hold for any step of the rebuilt occupant that does the plain things and goes by what is read and what is kept
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the kept record tested (Closet sib/Research/The_kept_record_tested_2026-12-23), 23 December 2026, 19:20. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 K3_first_part_for_any_step, K3_for_any_step, K2_for_any_step.
note: The proofs go through the step of the tree. The sentence on a kept record stays in the count (BASIS 74). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_For_any_step_that_goes_by_what_is_read_and_what_is_kept_readings_alike_are_followed_alike_a_run_walked_back_is_the_same_object_and_a_word_that_draws_nothing_always_runs
import Definitions.Def_APFSib_AStepThatGoesByWhatIsReadAndWhatIsKept

set_option autoImplicit false

namespace APFSib.AnyStep

section

open APFSib.K3OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ} (m : Made) (e : NNReal) (C : ℕ → NNReal) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

include hT in
theorem K3_first_part_for_any_step (he : 0 < e) (hn : 2 ≤ n) (stp : Steps m)
    (reads : GoesByWhatIsRead stp) :
    -- 14. the loops: a family that its walk back undoes, to every completed score; a run walked back is the same object, for nothing
    ((∀ L S, IsLoop (e : ℝ) T L S ↔ LoopNum L S) ∧
      (∀ (w : List (RMove n)) (x : StM m n), x.2 = ∅ → ∀ l ∈ [w ++ rwalkBack w, rwalkBack w ++ w], ∃ y : StM m n,
        Executes stp.R (after (holdsOf l) (Word.nil n)) x y ∧ y.2 = ∅ ∧ drawn (after (holdsOf l) (Word.nil n)) = ∅ ∧
          APFB01.physicalClass (CtOf stp e C n) y = APFB01.physicalClass (CtOf stp e C n) x) ∧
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
        APFB01.physicalClass (CtOf stp e C n) y = APFB01.physicalClass (CtOf stp e C n) x) := by
  obtain ⟨⟨h1, -, h3⟩, c15, c13, c13r, c16, c17, c18, c19, c20, c21, c22, h24, -⟩ := K3_on_the_rebuilt_occupant m e C T hT he hn
  exact ⟨⟨h1, fun w x hx => walked_back_for_any_step stp reads e C w x hx, h3⟩, c15, c13, c13r, c16, c17, c18, c19, c20, c21, c22, h24,
    fun k x y hx hy h => one_object stp reads e C y x (by rw [h, nor_any_number_of_them]) (by rw [hx, hy])⟩

end

end APFSib.AnyStep

namespace APFSib.AnyStep

section

open APFSib.K3OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun Filter

open Filter

variable {n : ℕ} (m : Made) (e : NNReal) (C : ℕ → NNReal) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

include hT in
theorem K3_for_any_step (he : 0 < e) (hn : 2 ≤ n) (stp : Steps m)
    (reads : GoesByWhatIsRead stp) :
    type_of% (K3_first_part_for_any_step m e C T hT he hn stp reads) ∧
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
        Executes stp.R (after (holdsOf l) (Word.nil _)) x y ∧ y.2 = ∅ ∧ drawn (after (holdsOf l) (Word.nil (rings n S.length))) = ∅ ∧
          APFB01.physicalClass (CtOf stp e C _) y = APFB01.physicalClass (CtOf stp e C _) x) ∧
    -- 13: the rate of change along the loops themselves is the count after a knock, and two families stand at nought with opposite rates
    (∀ r : Fin n, (∀ k : ℕ, CommonTurn n (((k : ℂ) + Complex.I) ^ 2 / ((k : ℂ) ^ 2 + 1))) ∧
      (∀ P : List (Outs n), Tendsto (fun k : ℕ => (k / 2 : ℝ) *
        (shown (((k : ℂ) + Complex.I) ^ 2 / ((k : ℂ) ^ 2 + 1) * famNum P r) - signedCount r P)) atTop (nhds (signedCount r (P.map cknock)))) ∧
      ∃ P Q : List (Outs n), signedCount r P = 0 ∧ signedCount r Q = 0 ∧ signedCount r (P.map cknock) = -2 ∧ signedCount r (Q.map cknock) = 2) ∧
    -- 24: with ring 0 turned by `z₀` and the rings read by `z`, no completed score of any kind sees it exactly when they are one turn
    ∀ (L₀ L : ℕ), 1 ≤ L₀ → 1 ≤ L → ∀ z₀ z : ℂ, ‖z₀‖ = 1 → ‖z‖ = 1 → ∀ A B : List ℕ, knockNum A = L₀ * z₀ → knockNum B = L * z →
      ((∀ (P : List (Outs (n + 1))) (E : List (Outs n)) (S : List (List (RMove n))),
        runScore (e : ℝ) T E S ((bothTurned A B P).map readAgainst) = runScore (e : ℝ) T E S (times (L₀ * L) (P.map readAgainst))) ↔ z = z₀) := by
  obtain ⟨-, h2, h3, h4, h14, rest⟩ := K3_with_the_circle_exact m e C T hT he hn
  refine ⟨K3_first_part_for_any_step m e C T hT he hn stp reads, h2, h3, h4, fun L S hS => ?_, rest⟩
  obtain ⟨W, w1, w2, -⟩ := h14 L S hS
  exact ⟨W, w1, w2, fun x hx => walked_back_for_any_step stp reads e C W x hx⟩

end

end APFSib.AnyStep

namespace APFSib.AnyStep

section

open APFSib.K2FixedClose

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant

open scoped ComplexOrder

variable {n : ℕ} (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

include hC hT in
theorem K2_for_any_step (he : 0 < e) (hn : 2 ≤ n) (stp : Steps m)
    (reads : GoesByWhatIsRead stp) :
    -- the closed-boundary architecture
    (∀ W : Word Fr n n, ((∀ x : StM m n, x.2 = ∅ → ∃ y, Executes stp.R W x y) ↔ resource n ⟨n, W⟩ = ∅) ∧
      (resource n ⟨n, W⟩ = ∅ → ∃ H : Hold (n + 1), (∀ x y : StM m n, Executes stp.R W x y → m.outs n y.1 = H.act (m.outs n x.1)) ∧
        (RespectsMerging H ↔ ∃ w : List (RMove n), ∀ x y : StM m n, Executes stp.R W x y →
          readAgainst (m.outs n y.1) = doneTo (holdsOf w) (readAgainst (m.outs n x.1))))) ∧
    -- strong contextual congruence
    (∀ S S' : List (List (RMove n)), StrongEq (e : ℝ) T S S' →
      (∀ V Un, StrongEq (e : ℝ) T (through V S Un) (through V S' Un)) ∧
        ∀ R R', StrongEq (e : ℝ) T R R' → StrongEq (e : ℝ) T (S ++ R) (S' ++ R')) ∧
    -- completed-record context totality
    (∀ w w' : List (RMove n), (∀ o p, runScore (e : ℝ) T [o] [w] [p] = runScore (e : ℝ) T [o] [w'] [p]) ↔
      ∀ (v : Word Fr n n) (x : StM m n), x.2 = ∅ →
        ((∃ y, Executes stp.R (after (holdsOf w) v) x y) ↔ ∃ y, Executes stp.R (after (holdsOf w') v) x y)) ∧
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
    (∀ b w : List (RMove n), CtOf stp e C n (seatM m n) ⟨n, testWord (loop b w) (marked (doneTo (loop b w) fun _ => true))⟩ ∧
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
      (densityOfMany L).PosSemidef ∧ (densityOfMany L).trace = 1 ∧ ∀ X, stateOfMany L X = (densityOfMany L * X).trace.re := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, rest⟩ := K2_with_a_fixed_reference T hT m e C hC he hn
  refine ⟨fun W => ?_, h2, fun w w' => (h3 w w').trans ((followed_alike_exactly_when_they_do_alike (theTrees m) (the_trees_does m) _ _).trans
    (followed_alike_exactly_when_they_do_alike stp reads _ _).symm), h4, h5, h6, h7, h8,
    fun b w => ⟨(and_can_follow_where_it_did stp e C _ _ _ rfl).2 (h9 b w).1, (h9 b w).2⟩, rest⟩
  have o := h1 W
  have d : resource n ⟨n, W⟩ = ∅ ↔ drawn W = ∅ :=
    ⟨nothing_drawn W, fun hd => o.1.1 fun x hx => no_drawing_always_runs (theTrees m) W x hd hx⟩
  refine ⟨⟨fun h => ?_, fun h x hx => no_drawing_always_runs stp W x (d.1 h) hx⟩, fun h => ?_⟩
  · rw [d]; by_contra hne
    obtain ⟨q, hq⟩ := some_preparation_stops_it stp W hne
    obtain ⟨z, hz⟩ := m.every n q
    exact hq (z, ∅) rfl hz (h (z, ∅) rfl)
  · obtain ⟨H, a, b⟩ := o.2 h
    have hd := d.1 h
    refine ⟨H, fun x y t => a (x.1, ∅) (y.1, ∅) (no_drawing_same_rings stp W x y hd t), b.trans
      ⟨fun ⟨w, hw⟩ => ⟨w, fun x y t => hw (x.1, ∅) (y.1, ∅) (no_drawing_same_rings stp W x y hd t)⟩, fun ⟨w, hw⟩ => ⟨w, fun x y t =>
        hw (x.1, ∅) (y.1, ∅) (no_drawing_runs stp W (x.1, ∅) (y.1, ∅) hd rfl (no_drawing_same_rings (theTrees m) W x y hd t))⟩⟩⟩

end

end APFSib.AnyStep
