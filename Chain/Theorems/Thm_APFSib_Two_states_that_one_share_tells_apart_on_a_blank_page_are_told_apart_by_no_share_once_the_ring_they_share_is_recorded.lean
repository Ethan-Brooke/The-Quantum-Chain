/-
name: APFSib_Two_states_that_one_share_tells_apart_on_a_blank_page_are_told_apart_by_no_share_once_the_ring_they_share_is_recorded
title: Two states that one share tells apart on a blank page are told apart by no share once the ring they share is recorded
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 On any context that has every hold there is, with two rings or more. One share is 1 on the first and 1 less one part in n on the second. In whole bills the same holds, each launch paying for its own record.
 Proved here: a_blank_page_tells_them, once_recorded_no_share_tells_them, what_a_record_takes, no_share_of_whole_bills_tells_them.
note: Sib 702, passed by Auditor 338 for the represented history of each launch. Each launch begins with nothing recorded and pays for its own record. A run is judged when it is done. The one unit more is what a record would add to a run that the strict rule does not let be done. A drawing that fails is no drawing. For a share to be read as a share, the price, N and L must be positive and the state left not nought. A companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world: record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TwoStatesWhoseRingsAllStandOneWayOrAsOftenAsNotOppositeToTheRingRecorded
import Theorems.Thm_APFSib_No_share_that_can_still_be_asked_for_sees_how_a_recorded_ring_stood_to_the_others_and_parting_a_family_by_how_an_output_reads_is_no_step_on_states
import Theorems.Thm_APFSib_A_record_made_on_the_way_adds_nothing_where_the_close_draws_all_that_stands_marked_and_what_goes_on_is_billed_what_was_spent_and_then_what_is_left
import Definitions.Def_APFSib_AFamilyPartedByHowOneOutputReads
import Definitions.Def_APFSib_AHistoryOfRunsAndDrawingsWithItsBookAndItsBillAndTheSharesOfWholeBills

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

variable {n k : ℕ} {F : Context n} {K : Finset (Rd n)}

variable {x y : Seen F} {s t : Fin n}

/-- **A blank page tells them apart:** one share is the whole, and the other is short of it by one part in `n` -/
theorem a_blank_page_tells_them {eps : ℝ} (he : 0 < eps) (T : Tests' F) (hx : x.reads = fun _ => true) (hy : y.reads = fun i => decide (i.1 = s)) (st : s ≠ t) (hn : 0 < n) {u : Own F}
    (hu : ract u.word = P (Equiv.swap s t)) :
    shareOf eps T 1 2 [[u, nothing]] (allAlike x hx hn).1 = 1 ∧ shareOf eps T 1 2 [[u, nothing]] (asOftenOpposite x y hx hn).1 = 1 - 1 / n := by
  have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have col : ∀ (f : Fin n → Fin n → ℂ) (i : Fin n), (∑ j, f i j * ((2 : ℂ)⁻¹ • (1 + P (Equiv.swap s t) : Matrix (Fin n) (Fin n) ℂ)) j i) = (2 : ℂ)⁻¹ * (f i i + f i (Equiv.swap s t i)) := fun f i => by
    have : ∀ j, f i j * ((2 : ℂ)⁻¹ • (1 + P (Equiv.swap s t) : Matrix (Fin n) (Fin n) ℂ)) j i = (2 : ℂ)⁻¹ * (if j = i then f i j else 0) + (2 : ℂ)⁻¹ * if j = Equiv.swap s t i then f i j else 0 := fun j => by
      have c : (i = Equiv.swap s t j) ↔ j = Equiv.swap s t i := ⟨fun h => by rw [h, Equiv.swap_apply_self], fun h => by rw [h, Equiv.swap_apply_self]⟩
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, P, Matrix.of_apply, smul_eq_mul, c]
      split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true]; ring
  constructor
  · rw [share_is he T le_rfl (by norm_num), back_of_the_swap hu]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    have : ∀ i : Fin n, (∑ j, densityOf (allAlike x hx hn).1 i j * ((2 : ℂ)⁻¹ • (1 + P (Equiv.swap s t) : Matrix (Fin n) (Fin n) ℂ)) j i) = (n : ℂ)⁻¹ := fun i => by
      refine (col (fun i j => densityOf [[x]] i j) i).trans ?_
      simp only [density_one hx]; ring
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_inv_cancel₀ n0]; rfl
  · rw [share_is he T le_rfl (by norm_num), back_of_the_swap hu]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    have : ∀ i : Fin n, (∑ j, densityOf (asOftenOpposite x y hx hn).1 i j * ((2 : ℂ)⁻¹ • (1 + P (Equiv.swap s t) : Matrix (Fin n) (Fin n) ℂ)) j i) =
        (n : ℂ)⁻¹ - (2 : ℂ)⁻¹ * (n : ℂ)⁻¹ * ((if i = s then 1 else 0) + if i = t then 1 else 0) := fun i => by
      refine (col (fun i j => densityOf [[x], [y]] i j) i).trans ?_
      simp only [density_two hx hy]
      by_cases a : i = s
      · subst a; simp [Equiv.swap_apply_left, st, st.symm]; ring
      · by_cases b : i = t
        · subst b; simp [Equiv.swap_apply_right, st.symm]; ring
        · rw [Equiv.swap_apply_of_ne_of_ne a b]; simp [a, b]; ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_inv_cancel₀ n0]
    have r : (1 - (2 : ℂ)⁻¹ * (n : ℂ)⁻¹ * (1 + 1)) = ((1 - 1 / n : ℝ) : ℂ) := by push_cast; ring
    rw [r, Complex.ofReal_re]

/-- **And no share does once the ring `s` is recorded,** whatever event is made of the runs that may still be done -/
theorem once_recorded_no_share_tells_them {eps : ℝ} (he : 0 < eps) (T : Tests' F) (hx : x.reads = fun _ => true) (hy : y.reads = fun i => decide (i.1 = s)) (hn : 0 < n) (hs : ∀ r, Open K r ↔ r ≠ s)
    {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) (E : List (List (Own F))) (hE : ∀ S ∈ E, ∀ u ∈ S, Leaves u K) :
    shareOf eps T N L E (allAlike x hx hn).1 = shareOf eps T N L E (asOftenOpposite x y hx hn).1 := by
  refine no_share_sees_it he T hN hL E hE _ _ fun i j c => ?_
  show densityOf [[x]] i j = densityOf [[x], [y]] i j
  rw [density_one hx, density_two hx hy, if_pos]
  rcases c with rfl | ⟨a, b⟩
  · exact Iff.rfl
  · exact ⟨fun h => absurd h ((hs i).1 a), fun h => absurd h ((hs j).1 b)⟩

/-- **All together, on any context that has every hold, with two rings or more.** The record is of a ring that reads the same in both states, and fully marked, so nothing stands between them but
how that ring stands to the rest -/
theorem what_a_record_takes (all : ∀ w : List (RMove n), Has F (ract w)) {s t : Fin n} (st : s ≠ t) (hn : 0 < n) : ∃ (G G' : State F),
    (∀ A ∈ G.1 ++ G'.1, ∀ z ∈ A, ∀ b, z.reads (s, b) = true) ∧
    (∃ E : List (List (Own F)), ∀ eps : ℝ, 0 < eps → ∀ T : Tests' F, shareOf eps T 1 2 E G.1 = 1 ∧ shareOf eps T 1 2 E G'.1 = 1 - 1 / n) ∧
    ∀ K : Finset (Rd n), (∀ r, Open K r ↔ r ≠ s) → ∀ E : List (List (Own F)), (∀ S ∈ E, ∀ u ∈ S, Leaves u K) → ∀ eps : ℝ, 0 < eps → ∀ (T : Tests' F) (N L : ℕ), 1 ≤ N → 1 ≤ L →
      shareOf eps T N L E G.1 = shareOf eps T N L E G'.1 := by
  obtain ⟨x, hx⟩ := alike_reads F
  obtain ⟨y, hy⟩ := opposite_reads F s
  obtain ⟨u, hu⟩ := all [.exch (Equiv.swap s t)]
  have hu' : ract u.word = P (Equiv.swap s t) := by simpa [ract, rmat] using hu
  let x' : Seen F := ⟨x, tested_with_all all x⟩
  let y' : Seen F := ⟨y, tested_with_all all y⟩
  have hx' : x'.reads = fun _ => true := hx
  have hy' : y'.reads = fun i => decide (i.1 = s) := hy
  refine ⟨allAlike x' hx' hn, asOftenOpposite x' y' hx' hn, ?_, ⟨[[u, nothing]], fun eps he T => a_blank_page_tells_them he T hx' hy' st hn hu'⟩, fun K hs E hE eps he T N L hN hL => once_recorded_no_share_tells_them he T hx' hy' hn hs hN hL E hE⟩
  intro A hA z hz b
  have : z = x' ∨ z = y' := by
    simp only [allAlike, asOftenOpposite, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl | rfl <;> simp at hz <;> tauto
  rcases this with rfl | rfl
  · exact congrFun hx (s, b)
  · exact (congrFun hy (s, b)).trans (by simp)

/-- **The same in whole bills.** Go on after the record, each launch paying for its own. One state has the rings that are left all marked. In the other they are as often as not all unmarked,
which is to stand opposite to the recorded ring. Every share of whole bills is the same on both -/
theorem no_share_of_whole_bills_tells_them {e : Fin k ≃ {r : Fin n // Open K r}} {x₀ : F.X} {eps : ℝ} (he : 0 < eps) (hk : 0 < k) (hK : ∀ i ∈ K, F.reads x₀ i = true)
    (T : Tests' (afterRecords F K e x₀)) {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) (E : List (List (Own (afterRecords F K e x₀)))) {x y : Seen (afterRecords F K e x₀)}
    (hx : x.reads = fun _ => true) (hy : y.reads = fun _ => false) : wholeShare eps T N L E [[x]] = wholeShare eps T N L E [[x], [y]] := by
  have b : famNum [y.reads] = fun _ => (1 : ℂ) := by
    simp only [famNum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hy]; funext r; simp [phases, ph]
  have two : outerOf (readsOf [[x], [y]]) = Matrix.of fun _ _ => (2 : ℂ) := by
    have a := outer_one hx
    have c : outerOf (readsOf [[x], [y]]) = outerOf (readsOf [[x]]) + vecMulVec (famNum [y.reads]) (star (famNum [y.reads])) := by simp [outerOf, readsOf]
    rw [c, a, b]; ext i j; simp only [vecMulVec_apply, Matrix.add_apply, Pi.star_apply, Matrix.of_apply, star_one, mul_one]; norm_num
  have d : densityOf [[x]] = densityOf [[x], [y]] := by
    ext i j
    rw [density_one hx, densityOf, rho, two]
    simp [Matrix.trace]
    ring
  have h1 := share_is he T hN hL E (allAlike x hx hk)
  have h2 := share_is he T hN hL E (asOftenOpposite x y hx hk)
  rw [the_share_of_whole_bills eps hK, the_share_of_whole_bills eps hK]
  refine h1.trans (Eq.trans ?_ h2.symm)
  show (densityOf [[x]] * _).trace.re = (densityOf [[x], [y]] * _).trace.re
  rw [d]

end APFSib.ItsOwnStates
