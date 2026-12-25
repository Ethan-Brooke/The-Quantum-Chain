/-
name: APFSib_A_context_with_the_common_knock_is_one_piece_exactly_when_it_meets_every_state_and_every_question_of_the_drawn_example_on_the_states_that_it_can_test
title: A context with the common knock is one piece exactly when it meets every state and every question of the drawn example on the states that it can test
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 No context does more. One with the common knock and in one piece does as much: some whole number of times over, every state of the example is had with the same density, from states that the context can test. So a test for every reading need not be asked.
 Proved here: go_reads, it_has_tests, Tests'.lists_at, Tests'.ok, after_reads, score_is, score_eq, own_eq, number_after, shareOf_eq, made_reads, share_is, every_number_is_had, every_state_is_had, matched, it_does_no_more, it_does_as_much, one_piece_exactly_when.
note: Sib 700, passed by Auditor 335. It is said of the states that the context can test, those from which a hold of its own leaves every output marked, and of states of one density, with merging and repetition allowed. The clauses on trials under a rule of the book are left out. A companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world: record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TestsAndScoresAndSharesOnTheStatesThatAContextCanTestAndWhatItIsToMatchOnStatesOfOneDensity
import Theorems.Thm_APFSib_A_state_is_tested_when_a_hold_of_the_contexts_own_leaves_every_output_marked_and_that_goes_by_the_reading_alone
import Theorems.Thm_APFSib_What_one_run_of_the_contexts_own_reads_and_then_another_is_what_the_two_one_after_the_other_read
import Theorems.Thm_APFSib_The_drawn_example_stands_for_every_context_of_as_many_rings_that_has_the_common_knock_and_tests_of_its_own_and_is_one_piece_and_no_context_does_more
import Definitions.Def_APFSib_TheStatesThatAContextCanTestAndFamiliesKeptApartOfThemAndTheirDensitiesAndWhatIsAskedOfAContext
import Definitions.Def_APFSib_OneRunOfTheContextsOwnAfterAnother
import Definitions.Def_APFSib_RunsAndTestsThatAreAContextsOwnItsSharesAndDensitiesAndWhatItIsForItsEventsToMatchTheDrawnExamples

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

variable {n : ℕ} (F : Context n)

variable {F}

theorem go_reads (u : Own F) (x : Seen F) : (Seen.go u x).reads = doneTo (holdsOf u.word) x.reads := u.does x.1

/-- **it has them, and nothing is asked** -/
theorem it_has_tests : Nonempty (Tests' F) := by
  classical
  refine ⟨⟨fun o => if h : ∃ x : Seen F, x.reads = o then h.choose.2.choose else nothing, fun x => ?_⟩⟩
  have h : ∃ y : Seen F, y.reads = x.reads := ⟨x, rfl⟩
  have e := h.choose.2.choose_spec
  rw [dif_pos h]
  exact (goes_by_the_reading _ (show F.reads x.1 = F.reads h.choose.1 from h.choose_spec.symm)).trans e

theorem Tests'.lists_at (T : Tests' F) (x : Seen F) : T.lists x.reads = holdsOf (T.test x.reads).word := by
  classical
  exact if_pos ⟨x, rfl⟩

theorem Tests'.ok (T : Tests' F) (o : Outs n) : Tests (T.lists o) o := by
  classical
  by_cases h : ∃ x : Seen F, x.reads = o
  · obtain ⟨x, rfl⟩ := h; rw [T.lists_at, Tests, ← go_reads]; exact T.marks x
  · rw [show T.lists o = testsOf (DrawnOccupant.such_tests_are_drawn (n := n)).choose o from if_neg h]
    exact they_test (DrawnOccupant.such_tests_are_drawn (n := n)).choose_spec o

theorem after_reads (S : List (Own F)) (P : List (Seen F)) : (after S P).map Seen.reads = endsAfter (words S) (P.map Seen.reads) := by
  simp only [after, endsAfter, words, List.map_flatMap, List.flatMap_map, List.map_map]
  exact List.flatMap_congr fun u _ => List.map_congr_left fun x _ => go_reads u x

theorem score_is (eps : ℝ) (T : Tests' F) (E : List (Seen F)) (S : List (Own F)) (P : List (Seen F)) :
    score eps T E S P = APFBuilder.AddedUp.runScore eps T.lists (E.map Seen.reads) (words S) (P.map Seen.reads) := by
  simp only [score, APFBuilder.AddedUp.runScore, APFBuilder.AddedUp.membersBills, endsOf, words, List.map_flatMap, List.flatMap_map, List.map_map]
  congr 1
  refine List.flatMap_congr fun e _ => List.flatMap_congr fun u _ => List.map_congr_left fun x _ => ?_
  simp only [Function.comp_def, net, standing, go_reads, T.lists_at]
  rw [doneTo_append]; rfl

theorem score_eq (eps : ℝ) (T : Tests' F) (E : List (Seen F)) (S : List (Own F)) (P : List (Seen F)) :
    score eps T E S P = eps * twoEnded (number P) (number E) (runNum (words S)) := by
  rw [score_is, APFBuilder.AddedUp.runScore_eq eps _ T.ok]; rfl

theorem own_eq (eps : ℝ) (T : Tests' F) (S : List (Own F)) (P : List (Seen F)) : own eps T S P = APFBuilder.AddedUp.ownScore eps T.lists (words S) (P.map Seen.reads) := by
  rw [own, score_is, after_reads]; rfl

theorem number_after (S : List (Own F)) (P : List (Seen F)) : number (after S P) = runNum (words S) *ᵥ number P := by
  rw [number, after_reads, endsAfter_num]; rfl

theorem shareOf_eq (eps : ℝ) (T : Tests' F) (N L : ℕ) (E : List (List (Own F))) (G : List (List (Seen F))) :
    shareOf eps T N L E G = APFBuilder.AddedUp.share eps T.lists N L (E.map words) (readsOf G) := by
  have a : ∀ S : List (Own F), (G.map fun P => own eps T S P).sum = APFBuilder.AddedUp.paid eps T.lists (words S) (readsOf G) := fun S => by
    rw [APFBuilder.AddedUp.paid, readsOf, List.map_map]; congr 1; exact List.map_congr_left fun P _ => own_eq eps T S P
  have b : (G.map fun P => own eps T (List.replicate L nothing) P).sum = APFBuilder.AddedUp.paid eps T.lists (reference n L) (readsOf G) := by
    rw [APFBuilder.AddedUp.paid, readsOf, List.map_map]; congr 1
    exact List.map_congr_left fun P _ => by
      rw [own_eq, Function.comp_apply, APFBuilder.AddedUp.ownScore_eq eps _ T.ok, APFBuilder.AddedUp.ownScore_eq eps _ T.ok, nothing_num]
  rw [shareOf, APFBuilder.AddedUp.share, b, List.map_map]; congr 2; exact List.map_congr_left fun S _ => a S

theorem made_reads (E : List (List (Own F))) (G : List (List (Seen F))) : readsOf (made E G) = endsKept (E.map words) (readsOf G) := by
  simp only [readsOf, made, endsKept, List.map_flatMap, List.flatMap_map, List.map_map]
  exact List.flatMap_congr fun P _ => List.map_congr_left fun S _ => after_reads S P

/-- a share is a trace, in any context at all -/
theorem share_is {eps : ℝ} (he : 0 < eps) (T : Tests' F) {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) (E : List (List (Own F))) (G : State F) :
    shareOf eps T N L E G.1 = (densityOf G.1 * backOf N L (E.map words)).trace.re := by
  rw [shareOf_eq]; exact (APFBuilder.AddedUp.the_share_is_a_trace eps he _ T.ok N L hN hL _ G.kept).1

/-- **In one piece, some whole number of times over, every number is had** from one state with every output marked, by merging the context's own runs -/
theorem every_number_is_had (hn : 0 < n) (knock : ∃ w ∈ holdsIn F, ract w = Complex.I • 1) (op : OnePiece (holdsIn F)) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ x₀ : Seen F, x₀.reads = (fun _ => true) ∧ ∀ P : List (Outs n), ∃ S : List (Own F), number (after S [x₀]) = (k : ℂ) • famNum P := by
  obtain ⟨k, en⟩ := one_piece_is_enough hn (doing_nothing_is_a_hold F) (fun w h w' h' => one_after_another F h h') knock op
  obtain ⟨x, hx⟩ := F.every fun _ => true
  refine ⟨k, en.1, ⟨x, all_marked_is_tested hx⟩, hx, fun P => ?_⟩
  choose b hb using APFSib.K2FixedClose.every_reading_is_prepared_by_a_run (n := n)
  obtain ⟨S', hS', e⟩ := times_a_family en (P.map b)
  obtain ⟨S, hS⟩ := own_family hS'
  refine ⟨S, ?_⟩
  have m : runNum (words S) = (k : ℂ) • runNum (P.map b) := by rw [← e, runNum, runNum, hS]
  have r : endsAfter (P.map b) [fun _ => true] = P := by
    simp only [endsAfter, List.flatMap_map, List.map_cons, List.map_nil, hb]; simp
  rw [number_after, m, smul_mulVec, show number [(⟨x, all_marked_is_tested hx⟩ : Seen F)] = famNum [fun _ => true] by show famNum [F.reads x] = _; rw [hx], ← endsAfter_num, r]

/-- **So every state of any kind has one like it,** with the same density, made of states that the context can test -/
theorem every_state_is_had (hn : 0 < n) (knock : ∃ w ∈ holdsIn F, ract w = Complex.I • 1) (op : OnePiece (holdsIn F)) (K : Kept n) : ∃ G : State F, densityOf G.1 = rho K.1 := by
  obtain ⟨k, hk, x₀, _, h⟩ := every_number_is_had hn knock op
  choose f hf using h
  have k0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  let G : List (List (Seen F)) := K.1.map fun P => after (f P) [x₀]
  have some : ∃ P ∈ G, number P ≠ 0 := by
    obtain ⟨P, hP, h⟩ := K.2
    exact ⟨_, List.mem_map_of_mem hP, by rw [hf]; exact smul_ne_zero k0 h⟩
  refine ⟨⟨G, some⟩, rho_times (c := (k : ℝ) * k) (by positivity) ?_⟩
  simp only [outerOf, readsOf, G, List.map_map]
  rw [← sum_times]; congr 1
  refine List.map_congr_left fun P _ => ?_
  simp only [Function.comp_def]
  rw [show famNum ((after (f P) [x₀]).map Seen.reads) = (k : ℂ) • famNum P from hf P, star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul]
  simp

/-- branch for branch, `k` times the number: then they match, against `k` times the reference -/
theorem matched {k : ℕ} (hk : 1 ≤ k) {E : List (List (Own F))} {E' : Lines.Ev n} (h : (E.map words).map runNum = (E'.map DrawnOccupant.words).map fun S => (k : ℂ) • runNum S) {N L : ℕ} (hN : 1 ≤ N)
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
  · intro eps eps' he he' T T' hT' G G' e
    rw [share_is he T hN (Nat.mul_pos hk hL), Lines.shareOf_eq hT', back, e]
    exact ((APFBuilder.AddedUp.the_share_is_a_trace eps' he' _ (they_test hT') N L hN hL _ (Lines.readState G')).1).symm
  · intro G G' e
    let K := G.kept
    let K' := Lines.readState G'
    have e' : rho K.1 = rho K'.1 := e
    obtain ⟨s, hs, os⟩ : ∃ s : ℝ, s ≠ 0 ∧ outerOf K.1 = (s : ℂ) • rho K.1 := ⟨_, (outerOf_big K.2).ne', outer_is K⟩
    obtain ⟨s', hs', os'⟩ : ∃ s : ℝ, s ≠ 0 ∧ outerOf K'.1 = (s : ℂ) • rho K'.1 := ⟨_, (outerOf_big K'.2).ne', outer_is K'⟩
    have k1 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [densityOf, Lines.densityOf, made_reads, Lines.made_eq]
    show rho (endsKept _ K.1) = rho (endsKept _ K'.1)
    refine rho_times (c := s / s' * (k * k)) (mul_ne_zero (div_ne_zero hs hs') (mul_ne_zero k1 k1)) ?_
    rw [outerOf_ends, outerOf_ends, os, os', e']
    have a : (E.map words).map (fun S => runNum S * ((s : ℂ) • rho K'.1) * (runNum S)ᴴ) =
        (E'.map DrawnOccupant.words).map fun S => ((s / s' * (k * k) : ℝ) : ℂ) • (runNum S * ((s' : ℂ) • rho K'.1) * (runNum S)ᴴ) := by
      have : (E.map words).map (fun S => runNum S * ((s : ℂ) • rho K'.1) * (runNum S)ᴴ) = ((E.map words).map runNum).map fun M => M * ((s : ℂ) • rho K'.1) * Mᴴ := by
        simp only [List.map_map, Function.comp_def]
      rw [this, h, List.map_map]
      refine List.map_congr_left fun S _ => ?_
      have u : (s' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs'
      simp only [Function.comp_def, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      congr 1; push_cast; simp; field_simp
    rw [a, sum_times]

/-- **No context does more.** Nothing at all is asked here -/
theorem it_does_no_more : (∀ G : State F, ∃ G' : Lines.KeptApart n, densityOf G.1 = Lines.densityOf G'.1) ∧
    ∀ (m N L : ℕ), 1 ≤ N → 1 ≤ L → ∀ M : Fin m → List (List (Own F)), ∃ M' : Fin m → Lines.Ev n, ∀ o, Matches (M o) N L (M' o) N L := by
  refine ⟨fun G => ?_, fun m N L hN hL M => ?_⟩
  · obtain ⟨G', e⟩ := Lines.every_state_is_read G.kept
    exact ⟨G', congrArg rho (congrArg Subtype.val e).symm⟩
  · choose M' h using fun o => Lines.event_twin ((M o).map words)
    refine ⟨M', fun o => ?_⟩
    have := matched (k := 1) le_rfl (E := M o) (E' := M' o) (by rw [← h o]; simp) hN hL
    rwa [one_mul] at this

/-- **And one in the class does as much,** on the states that it can test: every state of the example, and every measurement -/
theorem it_does_as_much (hn : 0 < n) (c : InClass F) : (∀ G' : Lines.KeptApart n, ∃ G : State F, densityOf G.1 = Lines.densityOf G'.1) ∧
    ∀ (m N L : ℕ), 1 ≤ N → 1 ≤ L → ∀ M' : Fin m → Lines.Ev n, ∃ k : ℕ, 1 ≤ k ∧ ∃ M : Fin m → List (List (Own F)), ∀ o, Matches (M o) N (k * L) (M' o) N L := by
  refine ⟨fun G' => every_state_is_had hn c.knock c.onePiece (Lines.readState G'), fun m N L hN hL M' => ?_⟩
  obtain ⟨k, en⟩ := one_piece_is_enough hn (doing_nothing_is_a_hold F) (fun w h w' h' => one_after_another F h h') c.knock c.onePiece
  have b : ∀ S : List (DataRun n), ∃ S' : List (Own F), runNum (words S') = (k : ℂ) • runNum (DrawnOccupant.words S) := fun S => by
    obtain ⟨S', h, e⟩ := times_a_family en (DrawnOccupant.words S)
    obtain ⟨S'', e'⟩ := own_family h
    exact ⟨S'', by rw [← e, runNum, runNum, e']⟩
  choose f hf using b
  exact ⟨k, en.1, fun o => (M' o).map f, fun o => matched en.1 (by simp only [List.map_map]; exact List.map_congr_left fun S _ => hf S) hN hL⟩

/-- **3. Exactly when.** A context whose own steps can do the common knock is one piece exactly when it meets every state and every question of the drawn example -/
theorem one_piece_exactly_when (hn : 0 < n) (knock : ∃ w ∈ holdsIn F, ract w = Complex.I • 1) (T : Tests' F) :
    OnePiece (holdsIn F) ↔ (∀ G' : Lines.KeptApart n, ∃ G : State F, densityOf G.1 = Lines.densityOf G'.1) ∧
      ∀ (E' : Lines.Ev n) (N L : ℕ), 1 ≤ N → 1 ≤ L → ∃ (E : List (List (Own F))) (N₁ L₁ : ℕ), 1 ≤ N₁ ∧ 1 ≤ L₁ ∧
        ∀ (T' : Outs n → DataRun n), MarksAll T' → ∀ (G : State F) (G' : Lines.KeptApart n), densityOf G.1 = Lines.densityOf G'.1 → shareOf 1 T N₁ L₁ E G.1 = Lines.shareOf 1 T' N L E' G'.1 := by
  constructor
  · intro op
    obtain ⟨a, b⟩ := it_does_as_much hn ⟨knock, op⟩
    refine ⟨a, fun E' N L hN hL => ?_⟩
    obtain ⟨k, hk, M, h⟩ := b 1 N L hN hL fun _ => E'
    exact ⟨M 0, N, k * L, hN, Nat.mul_pos hk hL, fun T' hT' G G' e => (h 0).shares 1 1 one_pos one_pos T T' hT' G G' e⟩
  · rintro ⟨st, all⟩ K hK
    obtain ⟨T', hT'⟩ := DrawnOccupant.such_tests_are_drawn (n := n)
    refine only_a_number (fun E' => ?_) knock
    obtain ⟨E, N₁, L₁, h1, h2, e⟩ := all E' 1 1 le_rfl le_rfl
    have : backOf N₁ L₁ (E.map words) = backOf 1 1 (E'.map DrawnOccupant.words) := by
      refine one_effect (effect_herm _ _ _) (effect_herm _ _ _) fun Z => ?_
      obtain ⟨Z', hZ'⟩ := Lines.every_state_is_read Z
      obtain ⟨G, hG⟩ := st Z'
      have r : Lines.densityOf Z'.1 = rho Z.1 := by rw [← hZ']; rfl
      have := e T' hT' G Z' hG
      rw [share_is one_pos T h1 h2, Lines.shareOf_eq hT', hG, r] at this
      rw [this, ← hZ']
      exact (APFBuilder.AddedUp.the_share_is_a_trace 1 one_pos _ (they_test hT') 1 1 le_rfl le_rfl _ (Lines.readState Z')).1
    rw [← this]; exact rests_goes_with_effects knock hK _ _ E

end APFSib.ItsOwnStates
