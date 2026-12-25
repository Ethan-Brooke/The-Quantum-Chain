/-
name: APFSib_K5_holds_on_every_context_with_the_common_knock_and_in_one_piece_of_two_rings_or_more_for_every_event_of_its_own_runs_beside_a_reference_of_any_size
title: K5 holds on every context with the common knock and in one piece of two rings or more for every event of its own runs beside a reference of any size
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 Beside the reference the event is one map with the reference let be. It keeps what is positive positive, and what it returns is a trace. The clause on trials is left out. This is not the K5 of record 258.
 Proved here: runNum_words_cons, numbers_at_second, beside_numbers, there_is_one_beside, either_order, density_times, every_density_of_one_family, returned_eq, returned_goes, K5_for_the_class.
note: Sib 700, passed by Auditor 335. It is said of the states that the context can test, those from which a hold of its own leaves every output marked, and of states of one density, with merging and repetition allowed. The clauses on trials under a rule of the book are left out. A companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world: record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AnEventOfAContextsOwnRunsBesideAReferenceAndK5ForAContextOfTheClass
import Theorems.Thm_APFSib_Any_two_contexts_are_members_of_some_context_and_if_both_have_the_common_knock_and_are_one_piece_so_is_every_context_that_has_them_as_members
import Definitions.Def_APFSib_WhatItIsForAContextToHaveTwoContextsAsItsMembersAndTheTwoSideBySide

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

open APFSib.Lines (pairs_settle runNum_seconds runNum_firsts)

variable {k n : ℕ} {F : Context n} {eps : ℝ}

theorem runNum_words_cons (u : Own F) (S : List (Own F)) : runNum (words (u :: S)) = ract u.word + runNum (words S) := by simp [words, runNum]

theorem numbers_at_second {C : Context (k * n)} {S : List (Own F)} {Z : List (Own C)} (h : List.Forall₂ AtSecond S Z) : runNum (words Z) = inSecond k (runNum (words S)) := by
  induction h with
  | nil => simp [words, runNum]
  | cons a _ ih => rw [runNum_words_cons, runNum_words_cons, ih, map_add, (second_iff _ _).1 a]

theorem beside_numbers {C : Context (k * n)} {E : List (List (Own F))} {Z : List (List (Own C))} (h : Beside E Z) : (Z.map words).map runNum = (besideReference k (E.map words)).map runNum := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    have c : ∀ (S : Branch n) (E : Event n), besideReference k (S :: E) = S.map (secondRun k) :: besideReference k E := fun _ _ => rfl
    rw [List.map_cons, List.map_cons, ih, List.map_cons, c, List.map_cons, numbers_at_second a, runNum_seconds]

theorem there_is_one_beside {R : Context k} {C : Context (k * n)} (b : Both R F C) (E : List (List (Own F))) : ∃ Z : List (List (Own C)), Beside E Z := by
  have one : ∀ S : List (Own F), ∃ Z : List (Own C), List.Forall₂ AtSecond S Z := fun S => by
    induction S with
    | nil => exact ⟨[], .nil⟩
    | cons v S ih => obtain ⟨Z, h⟩ := ih; obtain ⟨V, hV⟩ := b.second v; exact ⟨V :: Z, .cons hV h⟩
  induction E with
  | nil => exact ⟨[], .nil⟩
  | cons S E ih => obtain ⟨Z, h⟩ := ih; obtain ⟨Y, h'⟩ := one S; exact ⟨Y :: Z, .cons h' h⟩

/-- the two members' runs go in either order, from any state of the context -/
theorem either_order {R : Context k} {C : Context (k * n)} (u : Own R) (v : Own F) (Uo V : Own C) (hU : AtFirst u Uo) (hV : AtSecond v V) (z : C.X) :
    C.reads (C.run Uo.steps (C.run V.steps z)) = C.reads (C.run V.steps (C.run Uo.steps z)) := by
  have o := (the_members_runs_on_a_pair u.word v.word).2 (C.reads z)
  have hu : ract Uo.word = ract (firstRun n u.word) := by rw [(first_iff u Uo).1 hU, (a_members_run_in_the_context u.word v.word).1]
  have hv : ract V.word = ract (secondRun k v.word) := by rw [(second_iff v V).1 hV, (a_members_run_in_the_context u.word v.word).2]
  rw [Uo.does, V.does, V.does, Uo.does, ends_alike hu, ends_alike hv, ends_alike hv, ends_alike hu, o]

/-- two preparations, the one a number of times the other, have one density -/
theorem density_times {c : ℕ} (hc : c ≠ 0) (P Q : Prep n) (h : famNum P.1 = (c : ℂ) • famNum Q.1) : density P = density Q := by
  have c0 : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have a : twoEnded (famNum P.1) (famNum P.1) 1 = ((c : ℝ) * c) * twoEnded (famNum Q.1) (famNum Q.1) (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [h]
    show (star ((c : ℂ) • famNum Q.1) ⬝ᵥ (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ ((c : ℂ) • famNum Q.1)).re = _ * (star (famNum Q.1) ⬝ᵥ (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ famNum Q.1).re
    rw [star_smul, one_mulVec, one_mulVec, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, show star (c : ℂ) * (c : ℂ) = (((c : ℝ) * c : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]
  have b : vecMulVec (famNum P.1) (star (famNum P.1)) = ((c : ℝ) * c) • vecMulVec (famNum Q.1) (star (famNum Q.1)) := by
    rw [h, star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul]
    ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; push_cast; simp
  rw [density, density, a, b, smul_smul, mul_inv, mul_comm _ ((c : ℝ) * c), ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero c0 c0), one_mul]

/-- in the class, every preparation's density is that of a family that the context can test -/
theorem every_density_of_one_family (hn : 0 < n) (c : InClass F) (Q : Prep n) : ∃ (P : List (Seen F)) (h : number P ≠ 0), density (asPrep P h) = density Q := by
  obtain ⟨p, hp, x₀, _, h⟩ := every_number_is_had hn c.knock c.onePiece
  obtain ⟨S, hS⟩ := h Q.1
  have p0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have ne : number (after S [x₀]) ≠ 0 := by rw [hS]; exact smul_ne_zero p0 Q.2
  exact ⟨_, ne, density_times (show p ≠ 0 by omega) _ _ hS⟩

theorem returned_eq (T : Tests' F) (N L : ℕ) (E : List (List (Own F))) (P : List (Seen F)) : returned eps T N L E P = APFBuilder.AddedUp.returnedBy eps T.lists N L (E.map words) (P.map Seen.reads) := by
  have b : own eps T (List.replicate L nothing) P = APFBuilder.AddedUp.ownScore eps T.lists (reference n L) (P.map Seen.reads) := by
    rw [own_eq, APFBuilder.AddedUp.ownScore_eq eps _ T.ok, APFBuilder.AddedUp.ownScore_eq eps _ T.ok, nothing_num]
  rw [returned, APFBuilder.AddedUp.returnedBy, b, List.map_map]; congr 2; exact List.map_congr_left fun S _ => own_eq eps T S P

/-- what is returned goes by the numbers of the branches, whatever the tests -/
theorem returned_goes {T T' : Outs n → List (Hold n)} (hT : ∀ o, Tests (T o) o) (hT' : ∀ o, Tests (T' o) o) (N L : ℕ) {E E' : Event n} (h : E.map runNum = E'.map runNum) (P : List (Outs n)) :
    APFBuilder.AddedUp.returnedBy eps T N L E P = APFBuilder.AddedUp.returnedBy eps T' N L E' P := by
  have c : ∀ {T : Outs n → List (Hold n)} (_ : ∀ o, Tests (T o) o) (E : Event n), E.map (fun S => APFBuilder.AddedUp.ownScore eps T S P) = (E.map runNum).map fun M => eps * twoEnded (famNum P) (famNum P) (Mᴴ * M) := fun hT E => by
    rw [List.map_map]; exact List.map_congr_left fun S _ => APFBuilder.AddedUp.ownScore_eq eps _ hT S P
  rw [APFBuilder.AddedUp.returnedBy, APFBuilder.AddedUp.returnedBy, c hT, c hT', h, APFBuilder.AddedUp.ownScore_eq eps _ hT, APFBuilder.AddedUp.ownScore_eq eps _ hT']

/-- **K5 holds on every context of the class,** for every event of its own runs -/
theorem K5_for_the_class (he : 0 < eps) (hn : 2 ≤ n) (c : InClass F) (T : Tests' F) (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) (E : List (List (Own F))) : K5 F eps T N L E := by
  let ru : APFBuilder.AnyRule.AfterARecord := ⟨fun _ _ _ => True, fun s _ _ => s, fun s _ _ => s, fun _ _ => trivial, fun _ _ => rfl⟩
  choose T₀ h₀ using fun g : ℕ => DrawnOccupant.such_tests_are_drawn (n := g)
  have t₀ : ∀ (g : ℕ) (o : Outs g), Tests (testsOf (T₀ g) o) o := fun g => they_test (h₀ g)
  obtain ⟨_, ⟨_, _, _, D, hD⟩, b, _, ⟨d1, d2⟩, e, f, g1, g2⟩ :=
    APFSib.TheMoverDrawn.K5_by_crossings ⟨eps, he.le⟩ (fun g => ⟨eps, he.le⟩ * (2 * g : ℕ)) (fun g => le_rfl) he hn (fun g => testsOf (T₀ g)) t₀ N L hN hL (E.map words)
  have hn0 : 0 < n := by omega
  have acts : ∀ {k : ℕ} (C : Context (k * n)) (Z : List (List (Own C))), Beside E Z → act N L Z = withReference k (act N L E) := fun {k} C Z h => by
    rw [act, act, ← (b k).1, DrawnOccupant.act_goes_by_the_numbers N L (beside_numbers h)]
  have ret : ∀ {k : ℕ} (C : Context (k * n)) (T' : Tests' C) (Z : List (List (Own C))), Beside E Z → ∀ P : List (Seen C),
      returned eps T' N L Z P = APFBuilder.AddedUp.returnedBy eps (testsOf (T₀ (k * n))) N L (besideReference k (E.map words)) (P.map Seen.reads) := fun {k} C T' Z h P => by
    rw [returned_eq, returned_goes T'.ok (t₀ _) N L (beside_numbers h)]
  have mine : ∀ P : List (Seen F), returned eps T N L E P = APFBuilder.AddedUp.returnedBy eps (testsOf (T₀ n)) N L (E.map words) (P.map Seen.reads) := fun P => by
    rw [returned_eq, returned_goes T.ok (t₀ n) N L rfl]
  have all : ∀ q : ℝ → Prop, (∀ P : List (Seen F), number P ≠ 0 → q (returned eps T N L E P)) ↔ ∀ P : Prep n, q (APFBuilder.AddedUp.returnedBy eps (testsOf (T₀ n)) N L (E.map words) P.1) := fun q =>
    ⟨fun h Q => by
      obtain ⟨P, hP, dP⟩ := every_density_of_one_family hn0 c Q
      have := h P hP
      rw [mine] at this
      have x := (e (asPrep P hP)).trans (by rw [dP] : _ = ((actOf N L (E.map words) (density Q)).trace).re)
      rw [show APFBuilder.AddedUp.returnedBy eps (testsOf (T₀ n)) N L (E.map words) Q.1 = _ from (e Q).trans x.symm]; exact this,
     fun h P hP => by rw [mine]; exact h (asPrep P hP)⟩
  refine
    { beside_any := fun {k} R => ⟨sideBySide R F, any_two_are_members R F⟩
      stands := fun {k} R C h => ⟨there_is_one_beside h E, fun u v Uo V hU hV z => either_order u v Uo V hU hV z, fun r x y z e => a_pair_is_tested h r.knock x y z e⟩
      one_family_tells := fun R C r h => ?_
      let_be := fun {k} C Z h => ⟨acts C Z h, fun X Y => ?_, fun Ψ hΨ => ?_, fun h1 Q X => ?_⟩
      positive := ⟨fun {k} C Z h Q hQ => ?_, d2⟩
      returned_is := fun P h => ?_
      no_more := fun h => ?_
      the_whole := ⟨?_, fun h {k} C T' Z hZ P hP => ?_⟩ }
  · obtain ⟨D', hD', eD⟩ := every_density_of_one_family (Nat.mul_pos hn0 hn0) (the_class_is_closed hn0 hn0 h r c) D
    exact ⟨D', hD', by rw [eD]; exact hD⟩
  · rw [acts C Z h]; exact (b k).2.1 X Y
  · rw [acts C Z h]; exact (b k).2.2.1 Ψ hΨ
  · rw [acts C Z h]; exact (b k).2.2.2 h1 Q X
  · rw [acts C Z h]; exact d1 k Q hQ
  · rw [mine]; exact e (asPrep P h)
  · obtain ⟨f1, f2⟩ := f ((all fun r => r ≤ 1).1 h)
    exact ⟨f1, fun {k} C T' Z hZ P hP => by rw [ret C T' Z hZ]; exact f2 k (asPrep P hP)⟩
  · exact (all fun r => r = 1).trans g1
  · rw [ret C T' Z hZ]; exact g2 ((all fun r => r = 1).1 h) k (asPrep P hP)

end APFSib.ItsOwnStates
