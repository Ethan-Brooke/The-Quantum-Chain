/-
name: APFSib_The_drawn_example_stands_for_every_context_of_as_many_rings_that_has_the_common_knock_and_tests_of_its_own_and_is_one_piece_and_no_context_does_more
title: The drawn example stands for every context of as many rings that has the common knock and tests of its own and is one piece and no context does more
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 Every measurement made of a context's own runs has a match in the drawn example. Every measurement of the example has a match in a context that can do the common knock, can test each reading by a run of its own, and is one piece. Given the first two, the third holds exactly when every question is met. In the Lean the converse ranges over events. The file on bounded questions gives it for those.
 Proved here: Own.word_mem, Own.does, one_matrix, own_of, own_family, words_there, OwnTests.ok, after_reads, score_is, own_eq, nothing_num, shareOf_eq, made_reads, sum_times, rho_times, matched, every_context_is_inside, what_leaves_alone_is_matched, in_one_piece_it_has_no_less, own_tests_exactly_when_reached, one_effect, effect_herm, rests_goes_with_effects, one_piece_exactly_when_it_meets_every_question, the_example_stands_for_them, every_run_is_the_examples_own, some_run_is_the_common_knock, the_drawn_example_is_one, states_read_anything, matched_kinds, every_channel_is_approached_by_its_own, its_shares_are_traces.
note: Sib 699, passed by Auditor 334. Two contexts of as many rings are compared, at least one ring, on lists of readings that agree: the shares of whole bills and the densities left, against some whole number of times the reference. A match is not the same run and does not cost the same. The comparison is on a blank page. A companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world: record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_RunsAndTestsThatAreAContextsOwnItsSharesAndDensitiesAndWhatItIsForItsEventsToMatchTheDrawnExamples
import Theorems.Thm_APFSib_In_any_context_whose_own_steps_can_do_the_common_knock_the_score_is_a_bill_of_a_closed_run_and_families_are_told_alike_exactly_when_they_come_to_one_vector
import Theorems.Thm_APFSib_Some_whole_number_of_times_over_a_merge_of_runs_is_a_merge_of_the_contexts_own_holds_exactly_when_it_goes_with_everything_that_rests_in_the_context
import Theorems.Thm_APFSib_Every_context_whose_own_steps_can_do_the_common_knock_has_its_ends_whatever_it_is_made_of_and_however_few_its_holds
import Definitions.Def_APFSib_WhatIsAskedOfTheHoldsOfAContextAndWhatItIsForAThingToRestInIt
import Definitions.Def_APFSib_ThingsInWholeNumbersThatCanBeAddedAndTurnedAQuarterAndWhatItIsToBeAtRightAngles
import Definitions.Def_APFSib_TheEndsThatAContextHasSaidOfItsOwnHoldsAndOfWhatRestsInIt

set_option autoImplicit false

namespace APFSib.StandsFor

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

open scoped ComplexOrder

variable {n : ℕ} (F : Context n)

variable {F}

theorem Own.word_mem (u : Own F) : u.word ∈ holdsIn F := (every_hold_is_among_them F u.steps u.hold).choose_spec.1

theorem Own.does (u : Own F) (x : F.X) : F.reads (F.run u.steps x) = doneTo (holdsOf u.word) (F.reads x) := (every_hold_is_among_them F u.steps u.hold).choose_spec.2 x

/-- two runs of moves that do one thing to every reading have one matrix -/
theorem one_matrix {w w' : List (RMove n)} (h : ∀ x : F.X, doneTo (holdsOf w) (F.reads x) = doneTo (holdsOf w') (F.reads x)) : ract w = ract w' :=
  settled_by_the_readings _ _ fun o => by
    obtain ⟨x, rfl⟩ := F.every o
    rw [← a_run_does_what_its_matrix_does, ← a_run_does_what_its_matrix_does, h x]

/-- each of its holds is a run of its own -/
theorem own_of {w : List (RMove n)} (hw : w ∈ holdsIn F) : ∃ u : Own F, ract u.word = ract w := by
  obtain ⟨s, hs, e⟩ := hw
  exact ⟨⟨s, hs⟩, one_matrix (F := F) fun x => by rw [← Own.does, e]⟩

theorem own_family {S : List (List (RMove n))} (hS : There (holdsIn F) S) : ∃ S' : List (Own F), (words S').map ract = S.map ract := by
  induction S with
  | nil => exact ⟨[], rfl⟩
  | cons w S ih =>
    obtain ⟨S', e⟩ := ih fun v hv => hS v (List.mem_cons_of_mem _ hv)
    obtain ⟨u, hu⟩ := own_of (hS w (by simp))
    exact ⟨u :: S', by rw [words, List.map_cons, List.map_cons, List.map_cons, hu, ← e, words]⟩

theorem words_there (S : List (Own F)) : There (holdsIn F) (words S) := fun w hw => by obtain ⟨u, _, rfl⟩ := List.mem_map.1 hw; exact u.word_mem

theorem OwnTests.ok (T : OwnTests F) (o : Outs n) : Tests (T.lists o) o := by
  obtain ⟨x, rfl⟩ := F.every o; rw [Tests, OwnTests.lists, ← Own.does]; exact T.marks x

theorem after_reads (S : List (Own F)) (P : List F.X) : (after S P).map F.reads = endsAfter (words S) (P.map F.reads) := by
  simp only [after, endsAfter, words, List.map_flatMap, List.flatMap_map, List.map_map]
  exact List.flatMap_congr fun u _ => List.map_congr_left fun x _ => u.does x

theorem score_is (eps : ℝ) (T : OwnTests F) (E : List F.X) (S : List (Own F)) (P : List F.X) :
    score eps T E S P = APFBuilder.AddedUp.runScore eps T.lists (E.map F.reads) (words S) (P.map F.reads) := by
  simp only [score, APFBuilder.AddedUp.runScore, APFBuilder.AddedUp.membersBills, endsOf, words, List.map_flatMap, List.flatMap_map, List.map_map]
  congr 1
  refine List.flatMap_congr fun e _ => List.flatMap_congr fun u _ => List.map_congr_left fun x _ => ?_
  simp only [Function.comp_def, net, Own.does]
  rw [doneTo_append]; rfl

theorem own_eq (eps : ℝ) (T : OwnTests F) (S : List (Own F)) (P : List F.X) : own eps T S P = APFBuilder.AddedUp.ownScore eps T.lists (words S) (P.map F.reads) := by
  rw [own, score_is, after_reads]; rfl

theorem nothing_num (L : ℕ) : runNum (words (List.replicate L (nothing : Own F))) = runNum (reference n L) := by
  have o : ract (nothing : Own F).word = 1 := by
    rw [show (1 : Matrix (Fin n) (Fin n) ℂ) = ract [] from rfl]; exact one_matrix (F := F) fun x => by rw [← Own.does]; rfl
  rw [Lines.num_reference, runNum, words, List.map_replicate, List.map_replicate, List.sum_replicate, o, Nat.cast_smul_eq_nsmul]

theorem shareOf_eq (eps : ℝ) (T : OwnTests F) (N L : ℕ) (E : List (List (Own F))) (G : List (List F.X)) :
    shareOf eps T N L E G = APFBuilder.AddedUp.share eps T.lists N L (E.map words) (readsOf G) := by
  have a : ∀ S : List (Own F), (G.map fun P => own eps T S P).sum = APFBuilder.AddedUp.paid eps T.lists (words S) (readsOf G) := fun S => by
    rw [APFBuilder.AddedUp.paid, readsOf, List.map_map]; congr 1; exact List.map_congr_left fun P _ => own_eq eps T S P
  have b : (G.map fun P => own eps T (List.replicate L nothing) P).sum = APFBuilder.AddedUp.paid eps T.lists (reference n L) (readsOf G) := by
    rw [APFBuilder.AddedUp.paid, readsOf, List.map_map]; congr 1
    exact List.map_congr_left fun P _ => by
      rw [own_eq, Function.comp_apply, APFBuilder.AddedUp.ownScore_eq eps _ T.ok, APFBuilder.AddedUp.ownScore_eq eps _ T.ok, nothing_num]
  rw [shareOf, APFBuilder.AddedUp.share, b, List.map_map]; congr 2; exact List.map_congr_left fun S _ => a S

theorem made_reads (E : List (List (Own F))) (G : List (List F.X)) : readsOf (made E G) = endsKept (E.map words) (readsOf G) := by
  simp only [readsOf, made, endsKept, List.map_flatMap, List.flatMap_map, List.map_map]
  exact List.flatMap_congr fun P _ => List.map_congr_left fun S _ => after_reads S P

theorem sum_times {α V : Type*} [AddCommMonoid V] [Module ℂ V] (l : List α) (c : ℂ) (f : α → V) : (l.map fun a => c • f a).sum = c • (l.map f).sum := by
  rw [List.smul_sum, List.map_map]; rfl

theorem rho_times (c : ℝ) (hc : 0 < c) {A B : List (List (Outs n))} (h : outerOf A = (c : ℂ) • outerOf B) : rho A = rho B := by
  have c0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  rw [rho, rho, h, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, smul_smul, Complex.ofReal_mul, mul_inv, mul_comm (c : ℂ)⁻¹, mul_assoc, inv_mul_cancel₀ c0, mul_one]

/-- branch for branch, `k` times the number: then they match, against `k` times the reference -/
theorem matched {k : ℕ} (hk : 1 ≤ k) {E : List (List (Own F))} {E' : Lines.Ev n} (h : (E.map words).map runNum = (E'.map (DrawnOccupant.words)).map fun S => (k : ℂ) • runNum S) {N L : ℕ} (hN : 1 ≤ N)
    (hL : 1 ≤ L) : Matches E N (k * L) E' N L := by
  have k0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have back : backOf N (k * L) (E.map words) = backOf N L (E'.map DrawnOccupant.words) := by
    have a : (E.map words).map (fun S => (runNum S)ᴴ * runNum S) = (E'.map DrawnOccupant.words).map fun S => ((k : ℂ) * k) • ((runNum S)ᴴ * runNum S) := by
      have : (E.map words).map (fun S => (runNum S)ᴴ * runNum S) = ((E.map words).map runNum).map fun M => Mᴴ * M := by simp only [List.map_map, Function.comp_def]
      rw [this, h, List.map_map]; exact List.map_congr_left fun S _ => by simp [Matrix.conjTranspose_smul, smul_smul]
    rw [backOf, backOf, a, sum_times, smul_smul]; congr 1; push_cast
    have : (L : ℂ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
    have : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp
  constructor
  · intro eps eps' he he' T T' hT' G G' e kept
    let K : Kept n := ⟨readsOf G, kept⟩
    rw [shareOf_eq, Lines.shareOf_eq hT', ← e]
    rw [(APFBuilder.AddedUp.the_share_is_a_trace eps he _ T.ok N (k * L) hN (Nat.mul_pos hk hL) _ K).1, (APFBuilder.AddedUp.the_share_is_a_trace eps' he' _ (they_test hT') N L hN hL _ K).1, back]
  · intro G G' e
    rw [densityOf, Lines.densityOf, made_reads, Lines.made_eq, ← e]
    refine rho_times ((k : ℝ) * k) (by positivity) ?_
    rw [outerOf_ends, outerOf_ends]
    have a : (E.map words).map (fun S => runNum S * outerOf (readsOf G) * (runNum S)ᴴ) = (E'.map DrawnOccupant.words).map fun S => ((k : ℂ) * k) • (runNum S * outerOf (readsOf G) * (runNum S)ᴴ) := by
      have : (E.map words).map (fun S => runNum S * outerOf (readsOf G) * (runNum S)ᴴ) = ((E.map words).map runNum).map fun M => M * outerOf (readsOf G) * Mᴴ := by simp only [List.map_map, Function.comp_def]
      rw [this, h, List.map_map]; exact List.map_congr_left fun S _ => by simp [Matrix.conjTranspose_smul, smul_smul]
    rw [a, sum_times]; push_cast; rfl

/-- **1. Nothing is asked of the context.** Every measurement made of its own runs has a match in the drawn example, answer by answer, against the same reference -/
theorem every_context_is_inside {m : ℕ} (M : Fin m → List (List (Own F))) (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) :
    ∃ M' : Fin m → Lines.Ev n, ∀ o, Matches (M o) N L (M' o) N L := by
  choose M' h using fun o => Lines.event_twin ((M o).map words)
  refine ⟨M', fun o => ?_⟩
  have := matched (k := 1) le_rfl (E := M o) (E' := M' o) (by rw [← h o]; simp) hN hL
  rwa [one_mul] at this

/-- **2. With the common knock,** every measurement of the drawn example that leaves alone what rests in the context has a match made of its own runs -/
theorem what_leaves_alone_is_matched (knock : ∃ w ∈ holdsIn F, ract w = Complex.I • 1) {m : ℕ} (M' : Fin m → Lines.Ev n)
    (g : ∀ o, LeavesAlone (holdsIn F) ((M' o).map DrawnOccupant.words)) (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ M : Fin m → List (List (Own F)), ∀ o, Matches (M o) N (k * L) (M' o) N L := by
  have h := every_context_has_them F knock
  obtain ⟨k, hk, a⟩ := one_number_for_all h ((List.finRange m).flatMap fun o => (M' o).map DrawnOccupant.words) fun S hS => by
    obtain ⟨o, _, hS⟩ := List.mem_flatMap.1 hS; exact g o S hS
  have b : ∀ o, ∀ S ∈ M' o, ∃ S' : List (Own F), runNum (words S') = (k : ℂ) • runNum (DrawnOccupant.words S) := fun o S hS => by
    obtain ⟨Z, there, e⟩ := a (DrawnOccupant.words S) (List.mem_flatMap.2 ⟨o, List.mem_finRange o, List.mem_map_of_mem hS⟩)
    obtain ⟨S', e'⟩ := own_family there
    exact ⟨S', by rw [← e, runNum, runNum, e']⟩
  have ev : ∀ (E' : Lines.Ev n), (∀ S ∈ E', ∃ S' : List (Own F), runNum (words S') = (k : ℂ) • runNum (DrawnOccupant.words S)) →
      ∃ E : List (List (Own F)), (E.map words).map runNum = (E'.map DrawnOccupant.words).map fun S => (k : ℂ) • runNum S := fun E' => by
    induction E' with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons S E' ih =>
      intro c
      obtain ⟨E, e⟩ := ih fun Z hZ => c Z (List.mem_cons_of_mem _ hZ)
      obtain ⟨S', e'⟩ := c S (by simp)
      exact ⟨S' :: E, by simp only [List.map_cons, e, e']⟩
  choose M e using fun o => ev (M' o) (b o)
  exact ⟨k, hk, M, fun o => matched hk (e o) hN hL⟩

/-- **2. One piece:** every measurement of the drawn example, with nothing left out -/
theorem in_one_piece_it_has_no_less (knock : ∃ w ∈ holdsIn F, ract w = Complex.I • 1) (op : OnePiece (holdsIn F)) {m : ℕ} (M' : Fin m → Lines.Ev n) (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ M : Fin m → List (List (Own F)), ∀ o, Matches (M o) N (k * L) (M' o) N L :=
  what_leaves_alone_is_matched knock M' (fun o S _ K hK => by obtain ⟨c, rfl⟩ := op K hK; rw [mul_smul_comm, smul_mul_assoc, Matrix.mul_one, Matrix.one_mul]) N L hN hL

/-- **4. A context has tests of its own exactly when any reading can be reached** -/
theorem own_tests_exactly_when_reached : Nonempty (OwnTests F) ↔ Reached (holdsIn F) := by
  obtain ⟨y, hy⟩ := F.every fun _ => true
  constructor
  · rintro ⟨T⟩ o
    obtain ⟨x, rfl⟩ := F.every o
    obtain ⟨u', hu', e⟩ := every_hold_has_a_way_back F _ (T.test (F.reads x)).hold
    obtain ⟨w, hw, d⟩ := every_hold_is_among_them F u' hu'
    exact ⟨w, hw, by rw [← T.marks x, ← d, e]⟩
  · intro r
    choose w hw e using r
    have back : ∀ o, ∃ u : Own F, ∀ x, F.reads x = o → F.reads (F.run u.steps x) = fun _ => true := fun o => by
      obtain ⟨u, hu, d⟩ := hw o
      obtain ⟨u', hu', e'⟩ := every_hold_has_a_way_back F u hu
      obtain ⟨v, _, dv⟩ := every_hold_is_among_them F u' hu'
      refine ⟨⟨u', hu'⟩, fun x hx => ?_⟩
      have a : F.reads (F.run u y) = o := by rw [d, hy, e]
      rw [dv, hx, ← a, ← dv, e', hy]
    choose t ht using back
    exact ⟨⟨t, fun x => ht _ x rfl⟩⟩

/-- the states tell two effects apart: what is asked alike of every state is one thing -/
theorem one_effect {B C : Matrix (Fin n) (Fin n) ℂ} (hB : Bᴴ = B) (hC : Cᴴ = C) (h : ∀ G : Kept n, (rho G.1 * B).trace.re = (rho G.1 * C).trace.re) : B = C := by
  let D := B - C
  have hD : Dᴴ = D := by rw [conjTranspose_sub, hB, hC]
  have q : ∀ P : List (Outs n), (star (famNum P) ⬝ᵥ D *ᵥ famNum P).re = 0 := fun P => by
    by_cases z : famNum P = 0
    · simp [z]
    let K : Kept n := ⟨[P], P, List.mem_singleton.2 rfl, z⟩
    have k := h K
    have big := outerOf_big K.2
    have o : outerOf K.1 = vecMulVec (famNum P) (star (famNum P)) := by simp [K, outerOf]
    rw [← sub_eq_zero, ← Complex.sub_re, ← trace_sub, ← mul_sub, rho, smul_mul_assoc, trace_smul, smul_eq_mul, ← Complex.ofReal_inv, Complex.re_ofReal_mul] at k
    have := (mul_eq_zero.1 k).resolve_left (inv_ne_zero big.ne')
    rw [o, vecMulVec_mul, trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec] at this
    exact this
  have num : ∀ (a : Fin n) (x y : Bool), famNum (Joined.byItself a x y) = Pi.single a (2 * ph x y) := Joined.number_by_itself
  have add : ∀ P Q : List (Outs n), famNum (P ++ Q) = famNum P + famNum Q := fun P Q => by simp [famNum]
  have form : ∀ (a b : Fin n) (c d : ℂ), star (Pi.single a c : Fin n → ℂ) ⬝ᵥ D *ᵥ Pi.single b d = star c * D a b * d := fun a b c d => by
    rw [mulVec_single, ← Pi.single_star, single_dotProduct]; simp [mul_assoc]
  have diag : ∀ a, (D a a).re = 0 := fun a => by
    have := q (Joined.byItself a false false)
    rw [num, form] at this
    simp [ph] at this; linarith
  have herm : ∀ a b, D b a = star (D a b) := fun a b => by rw [← conjTranspose_apply, hD]
  have off : ∀ a b, D a b = 0 := fun a b => by
    have r := q (Joined.byItself a false false ++ Joined.byItself b false false)
    have i := q (Joined.byItself a false false ++ Joined.byItself b false true)
    rw [add, num, num, star_add, add_dotProduct, mulVec_add, dotProduct_add, dotProduct_add, form, form, form, form] at r i
    have da := diag a; have db := diag b
    have s := herm a b
    simp [ph, s] at r i
    refine Complex.ext ?_ ?_ <;> simp <;> linarith
  exact sub_eq_zero.1 (Matrix.ext off)

theorem effect_herm (N L : ℕ) (E : Event n) : (backOf N L E)ᴴ = backOf N L E := (backOf_pos N L E).isHermitian

/-- what rests goes with the effect of every event of the context's own -/
theorem rests_goes_with_effects (knock : ∃ w ∈ holdsIn F, ract w = Complex.I • 1) {K : Matrix (Fin n) (Fin n) ℂ} (hK : Rests (holdsIn F) K) (N L : ℕ) (E : List (List (Own F))) :
    backOf N L (E.map words) * K = K * backOf N L (E.map words) := by
  have h := every_context_has_them F knock
  have adj : Rests (holdsIn F) Kᴴ := fun w hw => by
    obtain ⟨w', hw', e⟩ := h.back w hw
    have := congrArg conjTranspose (hK w' hw')
    rw [conjTranspose_mul, conjTranspose_mul, e, conjTranspose_conjTranspose] at this
    exact this.symm
  have one : ∀ S : List (Own F), ((runNum (words S))ᴴ * runNum (words S)) * K = K * ((runNum (words S))ᴴ * runNum (words S)) := fun S => by
    have a := own_merges_go (words S) (words_there S) K hK
    have b := congrArg conjTranspose (own_merges_go (words S) (words_there S) Kᴴ adj)
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at b
    rw [Matrix.mul_assoc, a, ← Matrix.mul_assoc, ← b, Matrix.mul_assoc]
  rw [backOf, smul_mul_assoc, mul_smul_comm]; congr 1
  induction E with
  | nil => simp
  | cons S E ih => rw [List.map_cons, List.map_cons, List.sum_cons, Matrix.add_mul, Matrix.mul_add, one, ih]

/-- **3. Exactly when.** A context whose own steps can do the common knock, with tests of its own, is one piece exactly when every question of the drawn example is met by one of its own, with
the same share on every state -/
theorem one_piece_exactly_when_it_meets_every_question (knock : ∃ w ∈ holdsIn F, ract w = Complex.I • 1) (T : OwnTests F) :
    OnePiece (holdsIn F) ↔ ∀ (E' : Lines.Ev n) (N L : ℕ), 1 ≤ N → 1 ≤ L → ∃ (E : List (List (Own F))) (N₁ L₁ : ℕ), 1 ≤ N₁ ∧ 1 ≤ L₁ ∧
      ∀ (T' : Outs n → DataRun n), MarksAll T' → ∀ (G : List (List F.X)) (G' : List (Lines.Fam n)), readsOf G = G'.map (List.map data) → Some' G → shareOf 1 T N₁ L₁ E G = Lines.shareOf 1 T' N L E' G' := by
  constructor
  · intro op E' N L hN hL
    obtain ⟨k, hk, M, h⟩ := in_one_piece_it_has_no_less knock op (m := 1) (fun _ => E') N L hN hL
    exact ⟨M 0, N, k * L, hN, Nat.mul_pos hk hL, fun T' hT' G G' e s => (h 0).shares 1 1 one_pos one_pos T T' hT' G G' e s⟩
  · intro all K hK
    obtain ⟨T', hT'⟩ := DrawnOccupant.such_tests_are_drawn (n := n)
    have eff : ∀ E' : Lines.Ev n, backOf 1 1 (E'.map DrawnOccupant.words) * K = K * backOf 1 1 (E'.map DrawnOccupant.words) := fun E' => by
      obtain ⟨E, N₁, L₁, h1, h2, e⟩ := all E' 1 1 le_rfl le_rfl
      have : backOf N₁ L₁ (E.map words) = backOf 1 1 (E'.map DrawnOccupant.words) := by
        refine one_effect (effect_herm _ _ _) (effect_herm _ _ _) fun Z => ?_
        obtain ⟨Z', hZ'⟩ := Lines.every_state_is_read Z
        have r : ∃ G : List (List F.X), readsOf G = Z.1 := by
          choose g hg using fun P : List (Outs n) => (show ∃ Q : List F.X, Q.map F.reads = P from by
            choose s hs using F.every
            exact ⟨P.map s, by rw [List.map_map]; exact (List.map_congr_left fun o _ => hs o).trans (List.map_id _)⟩)
          exact ⟨Z.1.map g, by rw [readsOf, List.map_map]; exact (List.map_congr_left fun P _ => hg P).trans (List.map_id _)⟩
        obtain ⟨G, hG⟩ := r
        have rd : readsOf G = Z'.1.map (List.map data) := by rw [hG, ← hZ']; rfl
        have := e T' hT' G Z'.1 rd (by rw [Some', hG]; exact Z.2)
        rw [shareOf_eq, Lines.shareOf_eq hT', ← rd, hG, (APFBuilder.AddedUp.the_share_is_a_trace 1 one_pos _ T.ok N₁ L₁ h1 h2 _ Z).1,
          (APFBuilder.AddedUp.the_share_is_a_trace 1 one_pos _ (they_test hT') 1 1 le_rfl le_rfl _ Z).1] at this
        exact this
      rw [← this]; exact rests_goes_with_effects knock hK _ _ E
    have full := (APFSib.FewerMoves.all_the_matrices_exactly_when_none_is_stuck (n := n) (G := ⊤)).2 fun i j => ⟨Equiv.swap i j, trivial, Equiv.swap_apply_left i j⟩
    obtain ⟨κ, _, hκ⟩ := knock
    -- one branch, of doing nothing and one run, has the effect 2 + W + W*
    have two : ∀ w : List (RMove n), (ract w + (ract w)ᴴ) * K = K * (ract w + (ract w)ᴴ) := fun w => by
      obtain ⟨u, _, hu, _⟩ := DrawnOccupant.every_run_is_crossed w
      have a := eff [[DrawnOccupant.nothing, u]]
      have b : backOf 1 1 ([[DrawnOccupant.nothing, u]].map DrawnOccupant.words) = (2 : ℂ) • 1 + (ract w + (ract w)ᴴ) := by
        have c : runNum (DrawnOccupant.words [DrawnOccupant.nothing, u]) = 1 + ract w := by
          rw [← Lines.num_eq, Lines.num_cons, Lines.num_cons, Lines.does_eq, Lines.does_eq, DrawnOccupant.mat_nothing.1, hu]; simp [Lines.num]
        rw [backOf]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c]
        rw [conjTranspose_add, conjTranspose_one, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ract_unitary, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, two_smul]
        simp; abel
      rw [b, Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one] at a
      exact add_left_cancel a
    refine spanning_makes_one_piece full K fun w _ => ?_
    have x := two w
    have y := two (κ ++ w)
    rw [ract_app, hκ, smul_mul_assoc, Matrix.one_mul, conjTranspose_smul] at y
    have z : (2 : ℂ) • ract w = (ract w + (ract w)ᴴ) - Complex.I • (Complex.I • ract w + star Complex.I • (ract w)ᴴ) := by
      rw [smul_add, smul_smul, smul_smul, Complex.I_mul_I, show Complex.I * star Complex.I = 1 by simp, two_smul]
      simp
    have : ((2 : ℂ) • ract w) * K = K * ((2 : ℂ) • ract w) := by rw [z, Matrix.sub_mul, Matrix.mul_sub, x, smul_mul_assoc, y, mul_smul_comm]
    rw [smul_mul_assoc, mul_smul_comm] at this
    exact smul_right_injective _ (two_ne_zero (α := ℂ)) this

/-- **The example stands for them.** Every measurement of such a context has a match in the drawn example, and every measurement of the drawn example a match in it -/
theorem the_example_stands_for_them (c : InClass F) (m N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) :
    (∀ M : Fin m → List (List (Own F)), ∃ M' : Fin m → Lines.Ev n, ∀ o, Matches (M o) N L (M' o) N L) ∧
    ∀ M' : Fin m → Lines.Ev n, ∃ k : ℕ, 1 ≤ k ∧ ∃ M : Fin m → List (List (Own F)), ∀ o, Matches (M o) N (k * L) (M' o) N L :=
  ⟨fun M => every_context_is_inside M N L hN hL, fun M' => in_one_piece_it_has_no_less c.knock c.onePiece M' N L hN hL⟩

/-- the drawn example, as a context, has every run -/
theorem every_run_is_the_examples_own (w : List (RMove n)) : w ∈ holdsIn (DrawnOccupant.onTheData n) := by
  obtain ⟨u, d, _⟩ := DrawnOccupant.every_run_is_crossed w
  have e : ∀ (l : List (TheMoverDrawn.Name (n + 1) 2)) (x : Settled' n), (DrawnOccupant.onTheData n).run l x = DrawnOccupant.crossed l x := fun l => by
    induction l with
    | nil => exact fun x => rfl
    | cons a l ih =>
      intro x
      have c : (DrawnOccupant.onTheData n).run (a :: l) x = (DrawnOccupant.onTheData n).run l (DrawnOccupant.crossed [a] x) := List.foldl_cons ..
      exact c.trans ((ih _).trans (DrawnOccupant.crossed_append [a] l x).symm)
  have f : (DrawnOccupant.onTheData n).run u.lines = DrawnOccupant.crossed u.lines := funext (e u.lines)
  exact ⟨u.lines, f ▸ u.hold, fun x => by rw [f]; exact d x⟩

/-- some run is the common knock, from one ring up -/
theorem some_run_is_the_common_knock (hn : 0 < n) : ∃ w : List (RMove n), ract w = Complex.I • 1 := by
  obtain ⟨g, rfl⟩ : ∃ g, n = g + 1 := ⟨n - 1, by omega⟩
  exact ⟨APFSib.FewerMoves.round (g + 1) 1, by rw [APFSib.FewerMoves.round_num, pow_one]⟩

/-- **The drawn example is one of them,** at every number of rings, with its runs and tests as steps of its own -/
theorem the_drawn_example_is_one (n : ℕ) (hn : 0 < n) : InClass (DrawnOccupant.onTheData n) := by
  have full := (APFSib.FewerMoves.all_the_matrices_exactly_when_none_is_stuck (n := n) (G := ⊤)).2 fun i j => ⟨Equiv.swap i j, trivial, Equiv.swap_apply_left i j⟩
  obtain ⟨κ, hκ⟩ := some_run_is_the_common_knock hn
  refine ⟨⟨κ, every_run_is_the_examples_own κ, hκ⟩, own_tests_exactly_when_reached.2 fun o => ?_, spanning_makes_one_piece ?_⟩
  · obtain ⟨b, hb⟩ := APFSib.K2FixedClose.every_reading_is_prepared_by_a_run o; exact ⟨b, every_run_is_the_examples_own b, hb⟩
  · rw [eq_top_iff, ← full]; exact Submodule.span_mono (Set.image_mono fun w _ => every_run_is_the_examples_own w)

/-- a family of readings is read off a family of states of the context -/
theorem states_read_anything (Z : List (List (Outs n))) : ∃ G : List (List F.X), readsOf G = Z := by
  choose s hs using F.every
  exact ⟨Z.map (List.map s), by
    rw [readsOf, List.map_map]
    exact (List.map_congr_left fun P _ => by rw [Function.comp_apply, List.map_map]; exact (List.map_congr_left fun o _ => hs o).trans (List.map_id _)).trans (List.map_id _)⟩

/-- **What matches a question is a question, and what matches a change is a change** -/
theorem matched_kinds {E : List (List (Own F))} {E' : Lines.Ev n} {N L N' L' : ℕ} (h : Matches E N L E' N' L') {eps eps' : ℝ} (he : 0 < eps) (he' : 0 < eps') (T : OwnTests F) {T' : Outs n → DataRun n}
    (hT' : MarksAll T') : ((∀ G : List (List F.X), Some' G → shareOf eps T N L E G ≤ 1) ↔ ∀ G' : Lines.KeptApart n, Lines.shareOf eps' T' N' L' E' G'.1 ≤ 1) ∧
      ((∀ G : List (List F.X), Some' G → shareOf eps T N L E G = 1) ↔ ∀ G' : Lines.KeptApart n, Lines.shareOf eps' T' N' L' E' G'.1 = 1) := by
  have there' : ∀ G : List (List F.X), Some' G → ∃ G' : Lines.KeptApart n, shareOf eps T N L E G = Lines.shareOf eps' T' N' L' E' G'.1 := fun G s => by
    obtain ⟨G', e⟩ := Lines.every_state_is_read ⟨readsOf G, s⟩
    exact ⟨G', h.shares eps eps' he he' T T' hT' G G'.1 (congrArg Subtype.val e).symm s⟩
  have fro : ∀ G' : Lines.KeptApart n, ∃ G : List (List F.X), Some' G ∧ shareOf eps T N L E G = Lines.shareOf eps' T' N' L' E' G'.1 := fun G' => by
    obtain ⟨G, e⟩ := states_read_anything (F := F) (G'.1.map (List.map data))
    have s : Some' G := by rw [Some', e]; exact (Lines.readState G').2
    exact ⟨G, s, h.shares eps eps' he he' T T' hT' G G'.1 e s⟩
  refine ⟨⟨fun a G' => ?_, fun a G s => ?_⟩, ⟨fun a G' => ?_, fun a G s => ?_⟩⟩
  · obtain ⟨G, s, e⟩ := fro G'; rw [← e]; exact a G s
  · obtain ⟨G', e⟩ := there' G s; rw [e]; exact a G'
  · obtain ⟨G, s, e⟩ := fro G'; rw [← e]; exact a G s
  · obtain ⟨G', e⟩ := there' G s; rw [e]; exact a G'

/-- **So what the closing theorem says of the example it says of each.** Here for changes: every channel is approached by a change made of the context's own runs, on every state at once -/
theorem every_channel_is_approached_by_its_own (c : InClass F) {eps : ℝ} (he : 0 < eps) (T : OwnTests F) {r : ℕ} (K : Fin r → Matrix (Fin n) (Fin n) ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ (E : List (List (Own F))) (N L : ℕ), 1 ≤ N ∧ 1 ≤ L ∧ (∀ G : List (List F.X), Some' G → shareOf eps T N L E G = 1) ∧
      ∀ G : List (List F.X), Some' G → ∀ a b, ‖densityOf (made E G) a b - (∑ i, K i * densityOf G * (K i)ᴴ) a b‖ < ε := by
  obtain ⟨T', hT'⟩ := DrawnOccupant.such_tests_are_drawn (n := n)
  obtain ⟨p, hp⟩ := Lines.every_channel_is_approached he hT' K hK ε hε
  obtain ⟨k, hk, M, h⟩ := in_one_piece_it_has_no_less c.knock c.onePiece (m := 1) (fun _ => p.E) p.N p.L p.hN p.hL
  refine ⟨M 0, p.N, k * p.L, p.hN, Nat.mul_pos hk p.hL, (matched_kinds (h 0) he he T hT').2.2 p.all, fun G s a b => ?_⟩
  obtain ⟨G', e⟩ := Lines.every_state_is_read ⟨readsOf G, s⟩
  have e' : readsOf G = G'.1.map (List.map data) := (congrArg Subtype.val e).symm
  have d : densityOf G = Lines.densityOf G'.1 := by rw [densityOf, Lines.densityOf, e']
  rw [(h 0).leaves G G'.1 e', d]
  exact hp G' a b

/-- **and for answers:** the share of any event of any context with tests of its own is a trace, of the state's density and one matrix -/
theorem its_shares_are_traces {eps : ℝ} (he : 0 < eps) (T : OwnTests F) (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) (E : List (List (Own F))) :
    ∃ B : Matrix (Fin n) (Fin n) ℂ, B.PosSemidef ∧ ∀ G : List (List F.X), Some' G → shareOf eps T N L E G = (densityOf G * B).trace.re :=
  ⟨backOf N L (E.map words), backOf_pos _ _ _, fun G s => by rw [shareOf_eq]; exact (APFBuilder.AddedUp.the_share_is_a_trace eps he _ T.ok N L hN hL _ ⟨readsOf G, s⟩).1⟩

end APFSib.StandsFor
