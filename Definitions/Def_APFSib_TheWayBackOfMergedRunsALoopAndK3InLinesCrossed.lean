/-
name: APFSib_TheWayBackOfMergedRunsALoopAndK3InLinesCrossed
title: The way back of merged runs a loop and K3 in lines crossed
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: goBack, Loop, turns, onRing, K3. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_ATurnOfMergedRunsAndRunsThatTurnOneRingOrKeepOne
import Definitions.Def_APFSib_TheOutputsTwoSettledFormsHaveAlikeAndK1InLinesCrossed
import Definitions.Def_APFSib_FormalSumsOfRunsWhatIsLostOfThemAndK2InLinesCrossed
import Theorems.Thm_APFSib_Runs_merged_that_are_done_and_then_taken_back_leave_so_many_times_nothing_and_some_leave_most_rings_as_they_were_and_turn_the_others
import Theorems.Thm_APFSib_K1_holds_in_lines_crossed_on_the_occupant_drawn_in_marks_where_two_settled_forms_are_compared_by_a_bill_less_half_of_the_full_one
import Theorems.Thm_APFSib_K2_holds_in_lines_crossed_and_runs_merged_that_nothing_tells_apart_are_those_with_one_matrix_and_a_share_of_whole_bills_is_a_state_read_on_an_effect

set_option autoImplicit false

namespace APFSib.Lines

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K3OnTheOccupant APFSib.DrawnOccupant Filter Topology

variable {n : ℕ} {eps : ℝ} {T : Outs n → DataRun n}

/-- a run that takes a run back, and brings back every mark of the form -/
noncomputable def goBack (u : DataRun n) : DataRun n := (there_is_a_way_back u).choose

/-- **a loop:** runs merged that, done and then taken back, or taken back and then done, are `L` times `L` times nothing, for all that any question tells -/
def Loop (eps : ℝ) (T : Outs n → DataRun n) (L : ℕ) (S : List (DataRun n)) : Prop :=
  1 ≤ L ∧ Same eps T (andThen S (S.map goBack)) (List.replicate (L * L) nothing) ∧ Same eps T (andThen (S.map goBack) S) (List.replicate (L * L) nothing)

/-- the turns that loops make -/
def turns (eps : ℝ) (T : Outs n → DataRun n) : Set (Mt n) := {V | ∃ (L : ℕ) (S : List (DataRun n)), Loop eps T L S ∧ turn L S = V}

/-- the circle that ring `r` is turned by, off settled sequences that keep it -/
noncomputable def onRing (r : Fin n) (H : Subgroup (UN n)) (hH : H ≤ keepsRing r) : Seqs H →* Circle where
  toFun s := ⟨((at_ H s : UN n) : Mt n) r r, on_circle r _ _ (kept_at r hH s)⟩
  map_one' := by ext; simp
  map_mul' s t := by
    ext
    have e : ((at_ H (s * t) : UN n) : Mt n) *ᵥ Pi.single r 1 = (((at_ H s : UN n) : Mt n) r r * ((at_ H t : UN n) : Mt n) r r) • Pi.single r 1 := by
      rw [map_mul]
      show (((at_ H s : UN n) : Mt n) * ((at_ H t : UN n) : Mt n)) *ᵥ _ = _
      rw [← mulVec_mulVec, kept_at r hH t, mulVec_smul, kept_at r hH s, smul_smul, mul_comm]
    have := congrFun e r
    simp only [mulVec_single_one, Matrix.col_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at this
    exact this

/-- **K3, in lines crossed.** -/
structure K3 (eps : ℝ) (T : Outs n → DataRun n) : Prop where
  /-- a loop, for all that any question tells, is runs merged whose matrix is so many times a unitary one -/
  loops : ∀ (L : ℕ) (S : List (DataRun n)), Loop eps T L S ↔ 1 ≤ L ∧ (num S)ᴴ * num S = ((L : ℝ) * L) • 1
  /-- there and back is the same form, mark for mark -/
  there_and_back : ∀ (u : DataRun n) (x : Settled' n), crossed (goBack u).lines (crossed u.lines x) = x ∧ crossed u.lines (crossed (goBack u).lines x) = x
  /-- the turns are a group -/
  a_group : ∃ H : Subgroup (UN n), (∀ V : UN n, V ∈ H ↔ (V : Mt n) ∈ turns eps T) ∧ ∀ V ∈ turns eps T, ∃ V' : UN n, (V' : Mt n) = V
  /-- the way back is the inverse and the adjoint, and turns keep the score at nothing -/
  back_is : ∀ (L : ℕ) (S : List (DataRun n)), Loop eps T L S → turn L (S.map goBack) = (turn L S)ᴴ ∧ turn L (S.map goBack) * turn L S = 1 ∧ turn L S * turn L (S.map goBack) = 1 ∧
    (∀ x y : Fin n → ℂ, twoEnded (turn L S *ᵥ x) (turn L S *ᵥ y) 1 = twoEnded x y 1) ∧ ∀ x y : Fin n → ℂ, twoEnded (turn L S *ᵥ x) y 1 = twoEnded x (turn L (S.map goBack) *ᵥ y) 1
  faithful : ∀ x : Fin n → ℂ, x ≠ 0 → 0 < twoEnded x x 1
  /-- the common knock is the rate of turning: the signed count after it is the rate at which a ring's signed count goes when the ring is turned -/
  rate : ∀ (r : Fin n) (P : Fam n), signed r (after [knock n] P) = shown (Complex.I * number P r) ∧
    HasDerivAt (fun t : ℝ => shown (Complex.exp (t * Complex.I) * number P r)) (signed r (after [knock n] P)) 0 ∧ shown (number P r) = signed r P
  /-- two counts settle a ring's number, the count and the count after a knock, and one does not -/
  two_counts : ∀ r : Fin n, (∀ P Q : Fam n, number P r = number Q r ↔ signed r P = signed r Q ∧ signed r (after [knock n] P) = signed r (after [knock n] Q)) ∧
    ∃ x y : Settled' n, signed r [x] = signed r [y] ∧ signed r (after [knock n] [x]) ≠ signed r (after [knock n] [y])
  /-- one ring turned alone is seen by some share -/
  one_alone_is_seen : ∀ (r : Fin n) (z : ℂ), z ≠ 1 → ∀ (L : ℕ) (S : List (DataRun n)), Loop eps T L S → turn L S = turnOne r z →
    ∃ (P : Fam n) (u : DataRun n), shareOne eps T 1 (after S P) [u] ≠ shareOne eps T 1 P [u]
  /-- two loops have one turn exactly when nothing tells them apart, each taken as often as the other is long -/
  one_turn : ∀ (L L' : ℕ) (S S' : List (DataRun n)), 1 ≤ L → 1 ≤ L' → (turn L S = turn L' S' ↔ Same eps T (copies' L' S) (copies' L S'))
  /-- the turns come as near as asked to the whole circle for one ring, alone or not, and to every unitary map for all of them -/
  near_all : (∀ r : Fin n, closure {z : ℂ | ∃ V ∈ turns eps T, V *ᵥ Pi.single r 1 = z • Pi.single r 1} = Metric.sphere 0 1 ∧ closure {z : ℂ | turnOne r z ∈ turns eps T} = Metric.sphere 0 1) ∧
    closure (turns eps T) = {V : Mt n | Vᴴ * V = 1} ∧ ∀ k : ℕ, 1 ≤ k → ((3 + 4 * Complex.I) / 5) ^ k ≠ 1
  /-- and are of one piece: any turn is reached from nothing by turns, each as near the last as asked -/
  of_one_piece : (∀ r : Fin n, IsPathConnected (closure {z : ℂ | ∃ V ∈ turns eps T, V *ᵥ Pi.single r 1 = z • Pi.single r 1})) ∧ IsPathConnected (closure (turns eps T)) ∧
    ∀ V ∈ turns eps T, ∀ d : ℝ, 0 < d → ∃ (N : ℕ) (c : ℕ → Mt n), c 0 = 1 ∧ c N = V ∧ (∀ k, c k ∈ turns eps T) ∧ ∀ k < N, ∀ i j, ‖c (k + 1) i j - c k i j‖ < d
  /-- a turn of one ring carried to another ring is the same turn there -/
  carried_over : ∀ (r s : Fin n) (L : ℕ) (S : List (DataRun n)), Loop eps T L S → ∀ c : ℂ, turn L S *ᵥ Pi.single r 1 = c • Pi.single s 1 →
    ∀ z : ℂ, turn L S * turnOne r z * turn L (S.map goBack) = turnOne s z
  /-- a common turn goes with everything, and so does the common knock, on every form -/
  common_goes_with_all : (∀ (z : ℂ) (L : ℕ) (Z : List (DataRun n)), turn L Z = z • 1 → 1 ≤ L → ∀ S : List (DataRun n), Same eps T (andThen S Z) (andThen Z S)) ∧
    ∀ (u : DataRun n) (x : Settled' n), data (crossed u.lines (crossed (knock n).lines x)) = data (crossed (knock n).lines (crossed u.lines x))
  /-- the common knock is `i`: it is central, its square with nothing merged is nought, and so is it merged with its way back -/
  the_knock : reading n (MonoidAlgebra.of ℝ _ (knock n)) = Complex.I • 1 ∧
    (∀ X, MonoidAlgebra.of ℝ _ (knock n) * X - X * MonoidAlgebra.of ℝ _ (knock n) ∈ null eps T) ∧
    MonoidAlgebra.of ℝ _ (knock n) * MonoidAlgebra.of ℝ _ (knock n) + 1 ∈ null eps T ∧ MonoidAlgebra.of ℝ _ (goBack (knock n)) + MonoidAlgebra.of ℝ _ (knock n) ∈ null eps T ∧
    ∀ X, reading n (MonoidAlgebra.of ℝ _ (knock n) * X) = Complex.I • reading n X
  /-- what single runs do generates every complex map -/
  generated : Algebra.adjoin ℝ (Set.range (does (n := n))) = ⊤
  /-- a common turn changes no share, and is seen by a score unless it is no turn -/
  common_turn : ∀ (z : ℂ) (L : ℕ) (S : List (DataRun n)), Loop eps T L S → turn L S = z • 1 →
    (∀ N : ℕ, 1 ≤ N → ∀ P : Fam n, number P ≠ 0 → ∀ Q : List (DataRun n), shareOne eps T N (after S P) Q = shareOne eps T N P Q) ∧
    (z ≠ 1 → ∃ e x : Settled' n, score eps T [e] S [x] ≠ score eps T [e] (List.replicate L nothing) [x])
  /-- a turn's table is read off scores -/
  a_table : ∀ (L : ℕ) (S : List (DataRun n)) (e x : Settled' n), table n (turn L S) (data e) (data x) = score eps T [e] S [x] / (eps * L)
  /-- **the circle, exactly.** Sequences of turns that settle, told apart by their tables, are the unitary group. Those that keep one ring are `SO(2)`, told apart by that ring's
  signed counts. Those that turn one ring and nothing else are `SO(2)` too, told apart by their tables -/
  settled : ∃ H : Subgroup (UN n), (∀ V : UN n, V ∈ H ↔ (V : Mt n) ∈ turns eps T) ∧ Nonempty ((Seqs H ⧸ (at_ H).ker) ≃* UN n) ∧
    (∀ s t : Seqs H, at_ H s = at_ H t ↔ ∀ o p : Outs n, Tendsto (fun k => table n (s.1 k : Mt n) o p - table n (t.1 k : Mt n) o p) atTop (𝓝 0)) ∧
    ∀ r : Fin n, (∃ φ : Seqs (H ⊓ keepsRing r) →* Circle, (∀ s, (at_ _ s : Mt n) *ᵥ Pi.single r 1 = (φ s : ℂ) • Pi.single r 1) ∧
        Nonempty ((Seqs (H ⊓ keepsRing r) ⧸ φ.ker) ≃* specialOrthogonalGroup (Fin 2) ℝ) ∧
        ∀ s, s ∈ φ.ker ↔ ∀ P : Fam n, Tendsto (fun k => shown (((s.1 k : Mt n) *ᵥ number P) r)) atTop (𝓝 (signed r P))) ∧
      ∃ φ : Seqs (H ⊓ turnsOnly r) →* Circle, (∀ s, (at_ _ s : Mt n) = turnOne r (φ s)) ∧ Nonempty ((Seqs (H ⊓ turnsOnly r) ⧸ φ.ker) ≃* specialOrthogonalGroup (Fin 2) ℝ) ∧
        ∀ s, s ∈ φ.ker ↔ ∀ o p : Outs n, Tendsto (fun k => table n (s.1 k : Mt n) o p - table n 1 o p) atTop (𝓝 0)
  /-- how fine: with at most `2 N²` runs a common turn comes as near as `2 / N` to any asked, and no loop turns a ring by less than the root of two over how many runs it has -/
  how_fine : (∀ u : ℂ, ‖u‖ = 1 → ∀ N : ℕ, 1 ≤ N → ∃ (L : ℕ) (S : List (DataRun n)) (z : ℂ), Loop eps T L S ∧ turn L S = z • 1 ∧ ‖z - u‖ ≤ 2 / N ∧ S.length ≤ 2 * N ^ 2 ∧ L ≤ 2 * N ^ 2 ∧
      ∀ w ∈ S, ∃ k : ℕ, does w = Complex.I ^ k • 1) ∧
    ∀ (r : Fin n) (L : ℕ) (S : List (DataRun n)), Loop eps T L S → ∀ z : ℂ, turn L S *ᵥ Pi.single r 1 = z • Pi.single r 1 →
      L ≤ S.length ∧ (z ≠ 1 → 2 / (L : ℝ) ≤ ‖z - 1‖ ^ 2 ∧ 2 / (S.length : ℝ) ≤ ‖z - 1‖ ^ 2)
  /-- a loop is one run of a form with data rings for every member, and that run taken back is the loop taken back -/
  one_run : ∀ (L : ℕ) (S : List (DataRun n)), Loop eps T L S → ∃ W : DataRun (APFSib.K2OneRun.rings n S.length), ∀ (x : Settled' n) (z : Settled' (APFSib.K2OneRun.rings n S.length)),
    data z = many (data x) S.length → members S.length (data (crossed W.lines z)) = (after S [x]).map data ∧ members S.length (data (crossed (goBack W).lines z)) = (after (S.map goBack) [x]).map data
  /-- the rate again, along common turns that loops make; and two families that stand at nought and go opposite ways -/
  rate_along_loops : ∀ r : Fin n, (∀ k : ℕ, ∃ V ∈ turns eps T, V = (((k : ℂ) + Complex.I) ^ 2 / ((k : ℂ) ^ 2 + 1)) • 1) ∧
    (∀ P : Fam n, Tendsto (fun k : ℕ => (k : ℝ) / 2 * (shown (((k : ℂ) + Complex.I) ^ 2 / ((k : ℂ) ^ 2 + 1) * number P r) - signed r P)) atTop (𝓝 (signed r (after [knock n] P)))) ∧
    ∃ P Q : Fam n, signed r P = 0 ∧ signed r Q = 0 ∧ signed r (after [knock n] P) = -2 ∧ signed r (after [knock n] Q) = 2
  /-- with the reference's own line crossed too, no score sees it exactly when reference and data are turned alike -/
  reference_turned : ∀ (L₀ L : ℕ), 1 ≤ L₀ → 1 ≤ L → ∀ z₀ z : ℂ, ‖z₀‖ = 1 → ‖z‖ = 1 → ∀ A B : List ℕ, knockNum A = L₀ * z₀ → knockNum B = L * z →
    ((∀ (P E : Fam n) (S : List (DataRun n)), score eps T E S (bothCrossed A B P) = score eps T E S (many' (L₀ * L) P)) ↔ z = z₀)

end APFSib.Lines
