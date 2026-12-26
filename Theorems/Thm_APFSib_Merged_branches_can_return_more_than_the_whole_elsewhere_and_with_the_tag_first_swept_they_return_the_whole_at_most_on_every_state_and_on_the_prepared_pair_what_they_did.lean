/-
name: APFSib_Merged_branches_can_return_more_than_the_whole_elsewhere_and_with_the_tag_first_swept_they_return_the_whole_at_most_on_every_state_and_on_the_prepared_pair_what_they_did
title: Merged branches can return more than the whole elsewhere and with the tag first swept they return the whole at most on every state and on the prepared pair what they did
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 An example returns the whole on every state, and merged returns twice the whole. The cure is Auditor 340's: first merge runs of the tag's own that keep only the way it starts. There are such runs, as many as the tag has rings, where the tag has every hold.
 Proved here: after_thenAll, size_smul, size_nonneg, size_pos, size_zero, idle_is_whole, it_can_go_over, such_a_tag, unit_at, a_sweep_there_is, rest_size, part_at_most, part_of_a_pair, merged_first, first_on, number_swept, size_swept, size_prepared, a_family_there, share_by_size, sums_over, sum_get, on_one_family, nothing_from_nought, at_most_on_a_family, size_as_one, it_is_a_question, it_returns_the_same.
note: Sib 703 and its follow-up, passed by Auditor 340, 341 and 350. The limits are hers. The list of branches, the tag and its turns are supplied. What is equal is the shares, and not the histories or their cost, and no one device is claimed for every menu. The plain merge is right on the prepared pair and can return twice the whole elsewhere, so a question on every state takes the tag at right angles and the sweep, with a reference m times as large, and a complete measurement takes the outcome left over. The record says which branch for a fixed menu, read at the slot set beforehand. The tag is kept only where the pair has no steps but the two members' own: the full drawing has a way round it. A research companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world. Record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_RunsOfTheTagThatKeepOnlyTheWayItStartsAndTheBranchesSweptAndMergedAsOne
import Theorems.Thm_APFSib_The_outputs_of_a_spare_ring_say_which_branch_ran_at_one_unit_a_ring_of_the_tag_and_under_the_strict_rule_no_run_of_the_two_members_own_that_may_still_be_done_turns_the_tag
import Definitions.Def_APFSib_TagsTurnedByHalfTurnsAndARingKeptSpareThatStandsSideways

set_option autoImplicit false

namespace APFSib.ItsOwnStates.BranchTag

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

open scoped ComplexOrder Kronecker

variable {m n c : ℕ} {A : Context m} {F : Context n} {C : Context (m * n)} {eps : ℝ}

theorem after_thenAll (R S : List (Own F)) (P : List (Seen F)) : after (thenAll R S) P = after S (after R P) := by
  have go : ∀ (u v : Own F) (x : Seen F), Seen.go (Own.andThen u v) x = Seen.go v (Seen.go u x) := fun u v x => Subtype.ext (run_app _ _ _)
  simp only [after, thenAll, List.flatMap_assoc, List.flatMap_map, List.map_flatMap, List.map_map]
  exact List.flatMap_congr fun v _ => List.flatMap_congr fun u _ => List.map_congr_left fun x _ => go u v x

theorem size_smul (u : ℝ) (v : Fin n → ℂ) : size ((u : ℂ) • v) = u ^ 2 * size v := by
  rw [size, size, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.re_ofReal_mul]
  congr 2; rw [Complex.star_def, Complex.conj_ofReal]; push_cast; ring

theorem size_nonneg (v : Fin n → ℂ) : 0 ≤ size v := by
  rw [size, dotProduct, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _

theorem size_pos {v : Fin n → ℂ} (h : v ≠ 0) : 0 < size v := by
  refine lt_of_le_of_ne (size_nonneg _) fun z => h ?_
  have : star v ⬝ᵥ v = 0 := by
    refine Complex.ext z.symm ?_
    rw [dotProduct, Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_im]
  exact dotProduct_star_self_eq_zero.1 this

theorem size_zero : size (0 : Fin n → ℂ) = 0 := by simp [size]

variable (b : Both A F C) (hA : ∃ w ∈ holdsIn A, ract w = Complex.I • 1)

theorem idle_is_whole (he : eps ≠ 0) (T : Tests' F) (G : State F) : shareOf eps T 2 1 [[nothing], [nothing]] G.1 = 1 := by
  have pos : (G.1.map fun P => own eps T [nothing] P).sum ≠ 0 := by
    have e : (G.1.map fun P => own eps T [nothing] P) = G.1.map fun P => eps * size (number P) := List.map_congr_left fun P _ => by
      rw [own_is_size, show [(nothing : Own F)] = List.replicate 1 nothing from rfl, number_still, Nat.cast_one, one_smul]
    rw [e, List.sum_map_mul_left]
    refine mul_ne_zero he (ne_of_gt ?_)
    obtain ⟨P, hP, h⟩ := G.2
    refine lt_of_lt_of_le ?_ (List.single_le_sum (l := G.1.map fun P => size (number P)) (fun x hx => by obtain ⟨Q, _, rfl⟩ := List.mem_map.1 hx; exact size_nonneg _) _ (List.mem_map_of_mem hP))
    exact size_pos h
  rw [shareOf]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.replicate_one]
  push_cast; field_simp; norm_num

/-- **1. Merged, it can return twice the whole.** Two branches that both do nothing return the whole on every state. Merge them, each with its tag: the first leaves the tag alone, and the second turns it
by a turn that is undone when done twice. Take the two ways that the tag can then stand, as one family -/
theorem it_can_go_over (he : eps ≠ 0) (hm : 0 < m) (t : Tags A 2) (h0 : ∀ z : Seen A, (Seen.go (t.turn 0) z).reads = z.reads) (h1 : (Seen.go (t.turn 1) (t.at 1)).reads = t.start.reads)
    (P : List (Seen F)) (hP : number P ≠ 0) (T : Tests' C) : shareOf eps T 2 1 [together b t fun _ => [nothing]] [bothWays b hA t P] = 2 := by
  have go : ∀ (j : Fin 2) (a a' : Seen A), (Seen.go (t.turn j) a).reads = a'.reads → ∀ i r, number (after (withTag b (t.turn j) [nothing]) (P.map (beside b hA a))) (ringAt (i, r)) = phases a'.reads i * number P r := fun j a a' h i r => by
    rw [number_with_tag, h, show [(nothing : Own F)] = List.replicate 1 nothing from rfl, number_still, Nat.cast_one, one_smul]
  have back : (t.at 0).reads = t.start.reads := h0 _
  have twice : number (after (together b t fun _ => [nothing]) (bothWays b hA t P)) = ((2 : ℝ) : ℂ) • number (bothWays b hA t P) := by
    have e : ∀ S : List (Own C), number (after S (bothWays b hA t P)) = number (after S (P.map (beside b hA (t.at 0)))) + number (after S (P.map (beside b hA (t.at 1)))) := fun S => by
      rw [number_after, bothWays, number_app, mulVec_add, ← number_after, ← number_after]
    have f : ∀ R : List (Seen C), number (after (together b t fun _ => [nothing]) R) = number (after (withTag b (t.turn 0) [nothing]) R) + number (after (withTag b (t.turn 1) [nothing]) R) := fun R => by
      rw [together, after_flat, number_flat, ← List.ofFn_eq_map, List.sum_ofFn, Fin.sum_univ_two]
    rw [e, f, f]
    funext p
    obtain ⟨⟨i, r⟩, rfl⟩ := ringAt.surjective p
    simp only [Pi.add_apply, Pi.smul_apply, bothWays, number_app, smul_eq_mul]
    rw [go 0 _ (t.at 0) (h0 _), go 1 (t.at 0) (t.at 1) (by rw [go_reads, back, ← go_reads]; rfl), go 0 _ (t.at 1) (h0 _), go 1 _ (t.at 0) (h1.trans back.symm),
      number_beside _ _ P (all_beside b hA _ P), number_beside _ _ P (all_beside b hA _ P)]
    push_cast; ring
  have some : size (number (bothWays b hA t P)) ≠ 0 := by
    rw [sizes_add t (fun _ => number P) _ fun i r => by rw [bothWays, number_app, Pi.add_apply, number_beside _ _ P (all_beside b hA _ P), number_beside _ _ P (all_beside b hA _ P), Fin.sum_univ_two], Fin.sum_univ_two]
    have := size_pos hP
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  rw [shareOf]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [own_is_size, own_is_size, twice, number_still, size_smul, Nat.cast_one, one_smul]
  push_cast; field_simp

/-- and there is such a tag, on two rings -/
theorem such_a_tag {A : Context 2} (all : ∀ w : List (RMove 2), Has A (ract w)) : ∃ t : Tags A 2, (∀ z : Seen A, (Seen.go (t.turn 0) z).reads = z.reads) ∧ (Seen.go (t.turn 1) (t.at 1)).reads = t.start.reads := by
  obtain ⟨x, hx⟩ := A.every fun _ => true
  obtain ⟨h, eh⟩ := all (halfTurns [1])
  let a : Seen A := ⟨x, all_marked_is_tested hx⟩
  have ha : phases a.reads = fun _ => -1 := by
    have : a.reads = fun _ => true := hx
    rw [this]; exact funext phases_all
  have go : ∀ z : Seen A, phases (Seen.go h z).reads = fun i => (if i = 1 then -1 else 1) * phases z.reads i := fun z => by
    have := on_phases h z.1
    rw [eh, halfTurns_do _ (by simp)] at this
    refine this.trans (funext fun i => ?_)
    simp only [List.mem_singleton]; rfl
  refine ⟨⟨a, ![nothing, h], fun j j' ne => ?_⟩, fun z => rfl, ?_⟩
  · have k : ∀ j : Fin 2, phases (Seen.go ((![nothing, h] : Fin 2 → Own A) j) a).reads = fun i => if j = 1 ∧ i = 1 then 1 else -1 := fun j => by
      fin_cases j
      · refine (show phases (Seen.go nothing a).reads = phases a.reads from rfl).trans (ha.trans (funext fun i => ?_)); simp
      · refine (go a).trans (funext fun i => ?_); rw [ha]; fin_cases i <;> simp
    rw [k, k]
    revert ne
    fin_cases j <;> fin_cases j' <;> simp [dotProduct, Fin.sum_univ_two]
  · apply APFSib.K2OnTheOccupant.phases_tell_all
    refine (go _).trans (funext fun i => ?_)
    show (if i = 1 then (-1 : ℂ) else 1) * phases (Seen.go h a).reads i = phases a.reads i
    rw [congrFun (go a) i]
    by_cases k : i = 1 <;> simp [k]

theorem unit_at (o : Outs m) (i : Fin m) : star (phases o i) * phases o i = 1 := unit_ph _ _

/-- **There is one,** of as many runs as the tag has rings, where every hold there is is one of the tag's own. Each of its runs leaves the tag standing as it started -/
theorem a_sweep_there_is (hm : 0 < m) (all : ∀ w : List (RMove m), Has A (ract w)) (a : Seen A) : ∃ s : Sweep a, s.runs.length = m ∧ ∀ u ∈ s.runs, (Seen.go u a).reads = a.reads := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨w, hw⟩ := APFSib.K2FixedClose.every_reading_is_prepared_by_a_run a.reads
  obtain ⟨u, hu⟩ := all w
  obtain ⟨v, hv⟩ := every_hold_has_a_way_back A u.steps u.hold
  let back : Own A := ⟨v, hv.1⟩
  have b1 : ract back.word * ract w = 1 := by
    rw [← hu, ← andThen_word]
    rw [show (1 : Matrix (Fin m) (Fin m) ℂ) = ract [] from rfl]
    refine one_matrix (F := A) fun x => ?_
    rw [← Own.does]
    exact (congrArg A.reads (run_app _ _ x)).trans ((hv.2 x).trans rfl)
  have b2 : ract back.word = (ract w)ᴴ := by
    have := mul_eq_one_comm.1 (ract_unitary w)
    calc ract back.word = ract back.word * (ract w * (ract w)ᴴ) := by rw [this, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, b1, Matrix.one_mul]
  have e : ract w *ᵥ (fun _ => (1 : ℂ)) = -phases a.reads := by
    have := a_run_does_what_its_matrix_does w (fun _ => true)
    rw [hw, show phases (fun _ => true : Outs m) = -(fun _ => (1 : ℂ)) from funext phases_all, mulVec_neg] at this
    rw [this, neg_neg]
  choose σ hσ using fun k : Fin m => all [.exch (Equiv.addRight k)]
  have hσ' : ∀ k, ract (σ k).word = P (Equiv.addRight k) := fun k => by rw [hσ]; simp [ract, rmat]
  let f : Fin m → Own A := fun k => Own.andThen (Own.andThen back (σ k)) u
  have fw : ∀ k, ract (f k).word = ract w * (P (Equiv.addRight k) * (ract w)ᴴ) := fun k => by rw [andThen_word, andThen_word, hu, b2, hσ']
  have sum : ∑ k : Fin m, P (Equiv.addRight k) = vecMulVec (fun _ => (1 : ℂ)) (fun _ => 1) := by
    ext i j
    rw [Matrix.sum_apply, vecMulVec_apply, mul_one]
    simp only [P, Matrix.of_apply, Equiv.coe_addRight]
    refine (Finset.sum_eq_single (j - i) (fun k _ h => if_neg fun z => h ?_) (fun h => absurd (Finset.mem_univ _) h)).trans (if_pos ?_)
    · rw [z]; exact (add_sub_cancel_left i k).symm
    · exact (add_sub_cancel i j).symm
  refine ⟨⟨(List.finRange m).map f, ?_⟩, by simp, fun z hz => ?_⟩
  · have : runNum (words ((List.finRange m).map f)) = ∑ k, ract (f k).word := by
      rw [runNum, words, List.map_map, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]; rfl
    rw [this]
    simp only [fw]
    rw [← Finset.mul_sum, ← Finset.sum_mul, sum, vecMulVec_mul, mul_vecMulVec, e]
    have : (fun _ => (1 : ℂ)) ᵥ* (ract w)ᴴ = -star (phases a.reads) := by
      rw [← star_neg, ← e, star_mulVec]; congr 1; funext i; simp
    rw [this, neg_vecMulVec, vecMulVec_neg, neg_neg]
  · obtain ⟨k, _, rfl⟩ := List.mem_map.1 hz
    apply APFSib.K2OnTheOccupant.phases_tell_all
    refine (on_phases (f k) a.1).trans ?_
    have p : P (Equiv.addRight k) *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
      funext i
      simp only [P, mulVec, dotProduct, Matrix.of_apply, mul_one]
      exact (Finset.sum_eq_single (Equiv.addRight k i) (fun x _ h => if_neg h) (fun h => absurd (Finset.mem_univ _) h)).trans (if_pos rfl)
    have q : (ract w)ᴴ *ᵥ phases (A.reads a.1) = -fun _ => (1 : ℂ) := by
      rw [show phases (A.reads a.1) = -(ract w *ᵥ fun _ => (1 : ℂ)) by rw [e, neg_neg]; rfl, mulVec_neg, mulVec_mulVec, ract_unitary, one_mulVec]
    rw [fw, ← mulVec_mulVec, ← mulVec_mulVec, q, mulVec_neg, p, mulVec_neg, e, neg_neg]

/-- **What the sweep keeps, and what it leaves out, by size.** So the part kept is never too large -/
theorem rest_size (a : Seen A) (v : Fin (m * n) → ℂ) :
    size (fun p => (m : ℂ) * v p - phases a.reads (ringAt.symm p).1 * partOf a v (ringAt.symm p).2) = (m : ℝ) ^ 2 * size v - m * size (partOf a v) := by
  have sp : ∀ g : Fin (m * n) → ℂ, star g ⬝ᵥ g = ∑ r, ∑ i, star (g (ringAt (i, r))) * g (ringAt (i, r)) := fun g => by
    rw [dotProduct, ← Equiv.sum_comp ringAt, Fintype.sum_prod_type, Finset.sum_comm]; rfl
  have one : ∀ r, ∑ i, star ((m : ℂ) * v (ringAt (i, r)) - phases a.reads i * partOf a v r) * ((m : ℂ) * v (ringAt (i, r)) - phases a.reads i * partOf a v r) =
      (m : ℂ) ^ 2 * ∑ i, star (v (ringAt (i, r))) * v (ringAt (i, r)) - m * (star (partOf a v r) * partOf a v r) := fun r => by
    have w : star (partOf a v r) = ∑ i, star (v (ringAt (i, r))) * phases a.reads i := by
      rw [partOf, star_sum]; exact Finset.sum_congr rfl fun i _ => by rw [star_mul', star_star, mul_comm]
    have x : ∀ i, star ((m : ℂ) * v (ringAt (i, r)) - phases a.reads i * partOf a v r) * ((m : ℂ) * v (ringAt (i, r)) - phases a.reads i * partOf a v r) =
        (m : ℂ) ^ 2 * (star (v (ringAt (i, r))) * v (ringAt (i, r))) - (m * partOf a v r) * (star (v (ringAt (i, r))) * phases a.reads i) -
          (m * star (partOf a v r)) * (star (phases a.reads i) * v (ringAt (i, r))) + star (partOf a v r) * partOf a v r := fun i => by
      rw [star_sub, star_mul', star_mul', show star (m : ℂ) = m by simp]
      linear_combination (star (partOf a v r) * partOf a v r) * unit_at a.reads i
    simp only [x]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← w, show ∑ i, star (phases a.reads i) * v (ringAt (i, r)) = partOf a v r from rfl]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have all : star (fun p => (m : ℂ) * v p - phases a.reads (ringAt.symm p).1 * partOf a v (ringAt.symm p).2) ⬝ᵥ (fun p => (m : ℂ) * v p - phases a.reads (ringAt.symm p).1 * partOf a v (ringAt.symm p).2) =
      (((m : ℝ) ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ v) - ((m : ℝ) : ℂ) * (star (partOf a v) ⬝ᵥ partOf a v) := by
    rw [sp, sp, dotProduct]
    simp only [Equiv.symm_apply_apply, one]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; push_cast; rfl
  rw [size, all, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]; rfl

theorem part_at_most (hm : 0 < m) (a : Seen A) (v : Fin (m * n) → ℂ) : size (partOf a v) ≤ m * size v := by
  have h := (rest_size a v).symm ▸ size_nonneg _
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have : (m : ℝ) * size (partOf a v) ≤ m * (m * size v) := by nlinarith
  exact le_of_mul_le_mul_left this m0

theorem part_of_a_pair (a : Seen A) (P : List (Seen F)) : partOf a (number (P.map (beside b hA a))) = ((m : ℝ) : ℂ) • number P := by
  funext r
  simp only [partOf, number_beside a _ P (all_beside b hA a P), Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, unit_at, one_mul]]
  simp

theorem merged_first (R : List (Own A)) : runNum (words (R.map (atTag b))) = inFirst n (runNum (words R)) := by
  induction R with
  | nil => simp [words, runNum]
  | cons u R ih => rw [List.map_cons, runNum_words_cons, runNum_words_cons, ih, map_add, (first_iff u _).1 (atTag_is b u)]

theorem first_on (X : Matrix (Fin m) (Fin m) ℂ) (v : Fin (m * n) → ℂ) (i : Fin m) (r : Fin n) : (inFirst n X *ᵥ v) (ringAt (i, r)) = ∑ i', X i i' * v (ringAt (i', r)) := by
  rw [mulVec, dotProduct, ← Equiv.sum_comp ringAt, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i' _ => ?_
  have : ∀ r', inFirst n X (ringAt (i, r)) (ringAt (i', r')) = X i i' * (1 : Matrix (Fin n) (Fin n) ℂ) r r' := fun r' => by
    show (X ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)).submatrix ringAt.symm ringAt.symm _ _ = _
    rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl
  simp only [this, one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- swept, a family's number is the tag as it starts, beside the member's part -/
theorem number_swept {a : Seen A} (s : Sweep a) (Q : List (Seen C)) (i : Fin m) (r : Fin n) : number (after (s.runs.map (atTag b)) Q) (ringAt (i, r)) = phases a.reads i * partOf a (number Q) r := by
  rw [number_after, merged_first, s.keeps, first_on, partOf, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i' _ => by rw [vecMulVec_apply, Pi.star_apply, mul_assoc]

include hA in
/-- it asks the member's part, and nothing else of the family -/
theorem size_swept (t : Tags A c) (s : Sweep t.start) (S : Fin c → List (Own F)) (Q : List (Seen C)) (P : List (Seen F)) (κ : ℝ) (h : number P = (κ : ℂ) • partOf t.start (number Q)) :
    κ ^ 2 * size (number (after (sweptTogether b t s S) Q)) = m * ∑ j, size (number (after (S j) P)) := by
  have e : (κ : ℂ) • number (after (sweptTogether b t s S) Q) = number (after (together b t S) (P.map (beside b hA t.start))) := by
    rw [sweptTogether, after_thenAll, number_after, number_after (together b t S), ← mulVec_smul]
    congr 1
    funext p
    obtain ⟨⟨i, r⟩, rfl⟩ := ringAt.surjective p
    rw [Pi.smul_apply, number_swept b s, number_beside t.start _ P (all_beside b hA _ P), h]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [← size_smul, e]
  exact sizes_add t (fun j => number (after (S j) P)) _ fun i r => number_together b hA t S P i r

theorem size_prepared (a : Seen A) (P : List (Seen F)) : size (number (P.map (beside b hA a))) = m * size (number P) := by
  let t : Tags A 1 := ⟨a, fun _ => nothing, fun j j' h => absurd (Subsingleton.elim j j') h⟩
  rw [sizes_add t (fun _ => number P) _ fun i r => by rw [number_beside a _ P (all_beside b hA a P), Fin.sum_univ_one]; rfl, Fin.sum_univ_one]

/-- the member's part of any family is, some whole number of times over, the number of a family of the member's -/
theorem a_family_there (hn : 0 < n) (cl : InClass F) : ∃ k : ℕ, 1 ≤ k ∧ ∀ (a : Seen A) (Q : List (Seen C)), ∃ P : List (Seen F), number P = ((k : ℝ) : ℂ) • partOf a (number Q) := by
  obtain ⟨k, hk, x₀, _, h⟩ := every_number_is_had hn cl.knock cl.onePiece
  have u : ∀ b d b' d' : Bool, ∃ e : Bool × Bool, ph e.1 e.2 = star (ph b d) * ph b' d' := by
    intro b d b' d'
    cases b <;> cases d <;> cases b' <;> cases d' <;> simp [ph, Prod.exists, Bool.exists_bool, Complex.ext_iff]
  choose e he using u
  have one : ∀ (a : Seen A) (Q : List (Seen C)), ∃ P : List (Outs n), famNum P = partOf a (number Q) := fun a Q => by
    induction Q with
    | nil => exact ⟨[], by funext r; simp [partOf, number_nil, famNum]⟩
    | cons z Q ih =>
      obtain ⟨P, hP⟩ := ih
      let o : Fin m → Outs n := fun i p => if p.2 then (e (a.reads (i, false)) (a.reads (i, true)) (z.reads (ringAt (i, p.1), false)) (z.reads (ringAt (i, p.1), true))).2
        else (e (a.reads (i, false)) (a.reads (i, true)) (z.reads (ringAt (i, p.1), false)) (z.reads (ringAt (i, p.1), true))).1
      have ho : ∀ i r, phases (o i) r = star (phases a.reads i) * phases z.reads (ringAt (i, r)) := fun i r => he _ _ _ _
      refine ⟨(List.finRange m).map o ++ P, ?_⟩
      have l : famNum ((List.finRange m).map o ++ P) = famNum ((List.finRange m).map o) + famNum P := by simp [famNum]
      rw [l, hP, famNum, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
      funext r
      rw [Pi.add_apply, Finset.sum_apply, number_cons, partOf, partOf, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, mul_add]; congr 1; exact ho i r
  refine ⟨k, hk, fun a Q => ?_⟩
  obtain ⟨P, hP⟩ := one a Q
  obtain ⟨S, hS⟩ := h P
  exact ⟨_, by rw [hS, hP]; push_cast; rfl⟩

/-- a share, by sizes -/
theorem share_by_size {l : ℕ} {F : Context l} (T : Tests' F) (N L : ℕ) (E : List (List (Own F))) (G : List (List (Seen F))) :
    shareOf eps T N L E G = (E.map fun S => (G.map fun P => eps * size (number (after S P))).sum).sum / (N * (G.map fun P => eps * ((L : ℝ) ^ 2 * size (number P))).sum) := by
  rw [shareOf]
  simp only [own_is_size, number_still]
  rw [show (fun P : List (Seen F) => eps * size ((L : ℂ) • number P)) = fun P => eps * ((L : ℝ) ^ 2 * size (number P)) from funext fun P => by
    rw [show (L : ℂ) = ((L : ℝ) : ℂ) by push_cast; rfl, size_smul]]

theorem sums_over {α β : Type*} (l : List α) (l' : List β) (f : α → β → ℝ) : (l.map fun x => (l'.map fun y => f x y).sum).sum = (l'.map fun y => (l.map fun x => f x y).sum).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]

theorem sum_get {α : Type*} (l : List α) (g : α → ℝ) : ∑ j, g (l.get j) = (l.map g).sum := by
  rw [← List.sum_ofFn]; congr 1; conv_rhs => rw [← List.ofFn_get l, List.map_ofFn]
  rfl

theorem on_one_family (he : 0 < eps) {T : Tests' F} {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) (E : List (List (Own F))) {P : List (Seen F)} (hP : number P ≠ 0) :
    (E.map fun S => size (number (after S P))).sum = shareOf eps T N L E [P] * (N * ((L : ℝ) ^ 2 * size (number P))) := by
  have := size_pos hP
  have : (0 : ℝ) < N := by exact_mod_cast hN
  have : (0 : ℝ) < L := by exact_mod_cast hL
  rw [share_by_size]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [List.sum_map_mul_left]; field_simp

theorem nothing_from_nought (E : List (List (Own F))) {P : List (Seen F)} (hP : number P = 0) : (E.map fun S => size (number (after S P))).sum = 0 := by
  simp [number_after, hP, size_zero]

/-- a question's branches, on any family of the member's -/
theorem at_most_on_a_family (he : 0 < eps) {T : Tests' F} (q : Question eps T) (P : List (Seen F)) : (q.E.map fun S => size (number (after S P))).sum ≤ q.N * ((q.L : ℝ) ^ 2 * size (number P)) := by
  by_cases h : number P = 0
  · rw [nothing_from_nought _ h, h, size_zero]; simp
  · rw [on_one_family (T := T) he q.hN q.hL _ h]
    exact mul_le_of_le_one_left (by have := size_nonneg (number P); positivity) (q.most ⟨[P], P, by simp, h⟩)

include hA in
theorem size_as_one (t : Tags A c) (s : Sweep t.start) (E : List (List (Own F))) (h : E.length ≤ c) (Q : List (Seen C)) (P : List (Seen F)) (κ : ℝ) (e : number P = (κ : ℂ) • partOf t.start (number Q)) :
    κ ^ 2 * size (number (after (asOne b t s E h) Q)) = m * (E.map fun S => size (number (after S P))).sum := by
  rw [← sum_get E fun S => size (number (after S P))]; exact size_swept b hA (t.few h) s E.get Q P κ e

include hA in
/-- **3. The merged event, swept first, is a question of the pair.** On every state that the pair can test it returns the whole at most. The number of references is what it was, and each is `m` times as long -/
theorem it_is_a_question (he : 0 < eps) (hm : 0 < m) (hn : 0 < n) (cl : InClass F) {T : Tests' F} (q : Question eps T) (t : Tags A c) (s : Sweep t.start) (h : q.E.length ≤ c) (T' : Tests' C) (G : State C) :
    shareOf eps T' q.N (m * q.L) [asOne b t s q.E h] G.1 ≤ 1 := by
  obtain ⟨k, hk, fam⟩ := a_family_there (A := A) (C := C) hn cl
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have each : ∀ Q : List (Seen C), size (number (after (asOne b t s q.E h) Q)) ≤ q.N * (((m * q.L : ℕ) : ℝ) ^ 2 * size (number Q)) := fun Q => by
    obtain ⟨P, hP⟩ := fam t.start Q
    have x := size_as_one b hA t s q.E h Q P k hP
    have y := at_most_on_a_family he q P
    have z := part_at_most hm t.start (number Q)
    rw [show size (number P) = (k : ℝ) ^ 2 * size (partOf t.start (number Q)) by rw [hP, size_smul]] at y
    have N0 : (0 : ℝ) ≤ q.N := by positivity
    have : (k : ℝ) ^ 2 * size (number (after (asOne b t s q.E h) Q)) ≤ (k : ℝ) ^ 2 * (q.N * (((m * q.L : ℕ) : ℝ) ^ 2 * size (number Q))) := by
      rw [x]; push_cast
      calc (m : ℝ) * (q.E.map fun S => size (number (after S P))).sum ≤ m * (q.N * ((q.L : ℝ) ^ 2 * ((k : ℝ) ^ 2 * size (partOf t.start (number Q))))) := mul_le_mul_of_nonneg_left y m0.le
        _ = (m * q.N * (q.L : ℝ) ^ 2 * (k : ℝ) ^ 2) * size (partOf t.start (number Q)) := by ring
        _ ≤ (m * q.N * (q.L : ℝ) ^ 2 * (k : ℝ) ^ 2) * (m * size (number Q)) := mul_le_mul_of_nonneg_left z (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_left this (by positivity)
  rw [share_by_size]
  refine div_le_one_of_le₀ ?_ ?_
  · rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← List.sum_map_mul_left]
    exact List.sum_le_sum fun Q _ => by have := mul_le_mul_of_nonneg_left (each Q) he.le; linarith
  · refine mul_nonneg (by positivity) (List.sum_nonneg fun x hx => ?_)
    obtain ⟨Q, _, rfl⟩ := List.mem_map.1 hx
    have := size_nonneg (number Q); positivity

/-- **and on the prepared pair it returns what the branches kept apart return,** on every state of the member's -/
theorem it_returns_the_same (hm : 0 < m) (t : Tags A c) (s : Sweep t.start) (E : List (List (Own F))) (h : E.length ≤ c) (N L : ℕ) (T : Tests' F) (T' : Tests' C) (G : List (List (Seen F))) :
    shareOf eps T' N (m * L) [asOne b t s E h] (G.map (List.map (beside b hA t.start))) = shareOf eps T N L E G := by
  have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have top : ∀ P : List (Seen F), eps * size (number (after (asOne b t s E h) (P.map (beside b hA t.start)))) = (m : ℝ) ^ 3 * (E.map fun S => eps * size (number (after S P))).sum := fun P => by
    have x := size_as_one b hA t s E h (P.map (beside b hA t.start)) P (m : ℝ)⁻¹ (by rw [part_of_a_pair, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ m0, Complex.ofReal_one, one_smul])
    rw [List.sum_map_mul_left]
    have : size (number (after (asOne b t s E h) (P.map (beside b hA t.start)))) = (m : ℝ) ^ 2 * ((m : ℝ)⁻¹ ^ 2 * size (number (after (asOne b t s E h) (P.map (beside b hA t.start))))) := by field_simp
    rw [this, x]; ring
  have bottom : ∀ P : List (Seen F), eps * (((m * L : ℕ) : ℝ) ^ 2 * size (number (P.map (beside b hA t.start)))) = (m : ℝ) ^ 3 * (eps * ((L : ℝ) ^ 2 * size (number P))) := fun P => by rw [size_prepared]; push_cast; ring
  rw [share_by_size, share_by_size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.map_map, List.map_map]
  simp only [Function.comp_def, top, bottom]
  rw [List.sum_map_mul_left, List.sum_map_mul_left, sums_over E G, mul_left_comm, mul_div_mul_left _ _ (pow_ne_zero 3 m0)]

end APFSib.ItsOwnStates.BranchTag
