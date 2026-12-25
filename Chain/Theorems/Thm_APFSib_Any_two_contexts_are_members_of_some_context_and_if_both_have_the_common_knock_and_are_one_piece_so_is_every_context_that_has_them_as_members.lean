/-
name: APFSib_Any_two_contexts_are_members_of_some_context_and_if_both_have_the_common_knock_and_are_one_piece_so_is_every_context_that_has_them_as_members
title: Any two contexts are members of some context and if both have the common knock and are one piece so is every context that has them as members
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 The members' own runs test no state but a pair. That a context of two has m times n rings, and that two states together read the product, is the meaning that K4 already carries. It is not shown here.
 Proved here: ends_alike, first_iff, second_iff, any_two_are_members, goes_with_every_run, InClass.enough, Both.knock, the_class_is_closed, phases_all, phases_none, a_pair_is_tested, only_pairs_are_tested, some_state_is_not.
note: Sib 700, passed by Auditor 335. It is said of the states that the context can test, those from which a hold of its own leaves every output marked, and of states of one density, with merging and repetition allowed. The clauses on trials under a rule of the book are left out. A companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world: record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatItIsForAContextToHaveTwoContextsAsItsMembersAndTheTwoSideBySide
import Theorems.Thm_APFSib_A_state_is_tested_when_a_hold_of_the_contexts_own_leaves_every_output_marked_and_that_goes_by_the_reading_alone
import Theorems.Thm_APFSib_What_one_run_of_the_contexts_own_reads_and_then_another_is_what_the_two_one_after_the_other_read
import Theorems.Thm_APFSib_A_context_with_the_common_knock_is_one_piece_exactly_when_it_meets_every_state_and_every_question_of_the_drawn_example_on_the_states_that_it_can_test
import Definitions.Def_APFSib_TheStatesThatAContextCanTestAndFamiliesKeptApartOfThemAndTheirDensitiesAndWhatIsAskedOfAContext
import Definitions.Def_APFSib_OneRunOfTheContextsOwnAfterAnother
import Definitions.Def_APFSib_TestsAndScoresAndSharesOnTheStatesThatAContextCanTestAndWhatItIsToMatchOnStatesOfOneDensity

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

variable {k m n : ℕ}

theorem ends_alike {w w' : List (RMove n)} (h : ract w = ract w') (o : Outs n) : doneTo (holdsOf w) o = doneTo (holdsOf w') o := by
  apply APFSib.K2OnTheOccupant.phases_tell_all; rw [a_run_does_what_its_matrix_does, a_run_does_what_its_matrix_does, h]

/-- a run is at the first member exactly when its matrix is that member's, beside one -/
theorem first_iff {A : Context m} {C : Context (m * n)} (u : Own A) (Uo : Own C) : AtFirst (n := n) u Uo ↔ ract Uo.word = inFirst n (ract u.word) := by
  have f : ract (firstRun n u.word) = inFirst n (ract u.word) := (a_members_run_in_the_context u.word ([] : List (RMove n))).1
  have g : ∀ a (b : Outs n), doneTo (holdsOf (firstRun n u.word)) (across a b) = across (doneTo (holdsOf u.word) a) b := fun a b => ((the_members_runs_on_a_pair u.word ([] : List (RMove n))).1 a b).1
  refine ⟨fun h => ?_, fun h x b z e => ?_⟩
  · rw [← f]
    refine pairs_settle _ _ fun a b => ?_
    obtain ⟨x, rfl⟩ := A.every a
    obtain ⟨z, hz⟩ := C.every (across (A.reads x) b)
    rw [← a_run_does_what_its_matrix_does, ← a_run_does_what_its_matrix_does, g, ← u.does, ← hz, ← Uo.does, h x b z hz]
  · rw [Uo.does, e, ends_alike (h.trans f.symm), g, u.does]

theorem second_iff {B : Context n} {C : Context (m * n)} (v : Own B) (V : Own C) : AtSecond (m := m) v V ↔ ract V.word = inSecond m (ract v.word) := by
  have f : ract (secondRun m v.word) = inSecond m (ract v.word) := (a_members_run_in_the_context ([] : List (RMove m)) v.word).2
  have g : ∀ (a : Outs m) b, doneTo (holdsOf (secondRun m v.word)) (across a b) = across a (doneTo (holdsOf v.word) b) := fun a b => ((the_members_runs_on_a_pair ([] : List (RMove m)) v.word).1 a b).2
  refine ⟨fun h => ?_, fun h a y z e => ?_⟩
  · rw [← f]
    refine pairs_settle _ _ fun a b => ?_
    obtain ⟨y, rfl⟩ := B.every b
    obtain ⟨z, hz⟩ := C.every (across a (B.reads y))
    rw [← a_run_does_what_its_matrix_does, ← a_run_does_what_its_matrix_does, g, ← v.does, ← hz, ← V.does, h a y z hz]
  · rw [V.does, e, ends_alike (h.trans f.symm), g, v.does]

theorem any_two_are_members (A : Context m) (B : Context n) : Both A B (sideBySide A B) := by
  have hold : ∀ s : Own A ⊕ Own B, IsHold (sideBySide A B) ((sideBySide A B).run [s]) := fun s => by
    obtain ⟨H, hH⟩ := DrawnOccupant.a_word_is_one_hold (s.elim (fun u => firstRun n u.word) fun v => secondRun m v.word)
    exact what_rearranges_is_a_hold _ H fun x => hH x
  refine ⟨fun u => ⟨⟨[Sum.inl u], hold _⟩, fun x b z e => ?_⟩, fun v => ⟨⟨[Sum.inr v], hold _⟩, fun a y z e => ?_⟩⟩
  · rw [u.does]
    have z' : z = across (A.reads x) b := e
    subst z'
    exact ((the_members_runs_on_a_pair u.word ([] : List (RMove n))).1 _ _).1
  · rw [v.does]
    have z' : z = across a (B.reads y) := e
    subst z'
    exact ((the_members_runs_on_a_pair ([] : List (RMove m)) v.word).1 _ _).2

theorem goes_with_every_run {K : Matrix (Fin n) (Fin n) ℂ} (h : ∀ w : List (RMove n), ract w * K = K * ract w) : ∃ c : ℂ, K = c • 1 :=
  spanning_makes_one_piece ((APFSib.FewerMoves.all_the_matrices_exactly_when_none_is_stuck (n := n) (G := ⊤)).2 fun i j => ⟨Equiv.swap i j, trivial, Equiv.swap_apply_left i j⟩) K fun w _ => h w

theorem InClass.enough {F : Context n} (hn : 0 < n) (c : InClass F) : ∃ k, Enough (holdsIn F) k :=
  one_piece_is_enough hn (doing_nothing_is_a_hold F) (fun _ h _ h' => one_after_another F h h') c.knock c.onePiece

theorem Both.knock {A : Context m} {B : Context n} {C : Context (m * n)} (b : Both A B C) (h : ∃ w ∈ holdsIn A, ract w = Complex.I • 1) : ∃ w ∈ holdsIn C, ract w = Complex.I • 1 := by
  obtain ⟨w, hw, e⟩ := h
  obtain ⟨u, hu⟩ := own_of hw
  obtain ⟨Uo, hU⟩ := b.first u
  refine ⟨Uo.word, Uo.word_mem, ?_⟩
  rw [(first_iff u Uo).1 hU, hu, e, map_smul, map_one]

/-- **If both members are in the class, so is every context that has them** -/
theorem the_class_is_closed (hm : 0 < m) (hn : 0 < n) {A : Context m} {B : Context n} {C : Context (m * n)} (b : Both A B C) (a : InClass A) (a' : InClass B) : InClass C := by
  refine ⟨b.knock a.knock, fun K hK => ?_⟩
  obtain ⟨p, en⟩ := a.enough hm
  obtain ⟨q, el⟩ := a'.enough hn
  refine goes_with_every_run fun w => ?_
  obtain ⟨S, hS, e⟩ := the_two_members_holds_generate en el (APFSib.K2OnTallies.ractZ w)
  rw [APFSib.K2OnTallies.ractZ_map] at e
  have each : ∀ s ∈ S, ract s * K = K * ract s := fun s hs => by
    obtain ⟨v, hv, v', hv', rfl⟩ := hS s hs
    obtain ⟨u, hu⟩ := own_of hv
    obtain ⟨u', hu'⟩ := own_of hv'
    obtain ⟨Uo, hU⟩ := b.first u
    obtain ⟨V, hV⟩ := b.second u'
    have x := hK _ Uo.word_mem
    have y := hK _ V.word_mem
    rw [(first_iff u Uo).1 hU, hu] at x
    rw [(second_iff u' V).1 hV, hu'] at y
    rw [ract_app, (a_members_run_in_the_context v v').1, (a_members_run_in_the_context v v').2]
    rw [Matrix.mul_assoc, y, ← Matrix.mul_assoc, x, Matrix.mul_assoc]
  have all : runNum S * K = K * runNum S := by
    clear e hS
    induction S with
    | nil => simp [runNum]
    | cons s S ih =>
      rw [show runNum (s :: S) = ract s + runNum S by simp [runNum], Matrix.add_mul, Matrix.mul_add, each s (by simp), ih fun t ht => each t (List.mem_cons_of_mem _ ht)]
  rw [e, smul_mul_assoc, mul_smul_comm] at all
  have p0 : (p : ℂ) * q ≠ 0 := mul_ne_zero (by exact_mod_cast (show p ≠ 0 from Nat.one_le_iff_ne_zero.1 en.1)) (by exact_mod_cast (show q ≠ 0 from Nat.one_le_iff_ne_zero.1 el.1))
  exact smul_right_injective _ p0 all

theorem phases_all (i : Fin n) : phases (fun _ => true : Outs n) i = -1 := by simp [phases, ph]

theorem phases_none (i : Fin n) : phases (fun _ => false : Outs n) i = 1 := by simp [phases, ph]

/-- **A pair of states that the members can test is a state that the context can test** -/
theorem a_pair_is_tested {A : Context m} {B : Context n} {C : Context (m * n)} (b : Both A B C) (h : ∃ w ∈ holdsIn A, ract w = Complex.I • 1) (x : Seen A) (y : Seen B) (z : C.X)
    (e : C.reads z = across x.reads y.reads) : Tested C z := by
  obtain ⟨u, hu⟩ := x.2
  obtain ⟨v, hv⟩ := y.2
  obtain ⟨κ, hκ, eκ⟩ := b.knock h
  obtain ⟨c, hc⟩ := own_of hκ
  obtain ⟨Uo, hU⟩ := b.first u
  obtain ⟨V, hV⟩ := b.second v
  refine ⟨Own.andThen (Own.andThen (Own.andThen Uo V) c) c, ?_⟩
  show C.reads (C.run (((Uo.steps ++ V.steps) ++ c.steps) ++ c.steps) z) = _
  rw [run_app, run_app, run_app]
  have r : C.reads (C.run V.steps (C.run Uo.steps z)) = across (fun _ => true) (fun _ => true) := by
    rw [← hu, ← hv]; exact hV _ y.1 _ (hU x.1 _ z e)
  apply APFSib.K2OnTheOccupant.phases_tell_all
  rw [c.does, c.does, r, a_run_does_what_its_matrix_does, a_run_does_what_its_matrix_does, hc, eκ, mulVec_mulVec]
  funext i
  obtain ⟨⟨i, j⟩, rfl⟩ := ringAt.surjective i
  have q : (Complex.I • (1 : Matrix (Fin (m * n)) (Fin (m * n)) ℂ)) * (Complex.I • 1) = (-1 : ℂ) • 1 := by rw [smul_mul_smul_comm, Complex.I_mul_I, Matrix.one_mul]
  rw [q, smul_mulVec, one_mulVec, Pi.smul_apply, a_pair_reads_the_product, phases_all, phases_all, phases_all]; simp

/-- **The members' own runs test no state but a pair** -/
theorem only_pairs_are_tested (A : Context m) (B : Context n) (z : (sideBySide A B).X) (h : Tested (sideBySide A B) z) : ∃ a b, z = across a b := by
  have keeps : ∀ (l : List (Own A ⊕ Own B)) (o : Outs (m * n)), (∃ a b, o = across a b) → ∃ a b, (sideBySide A B).run l o = across a b := fun l => by
    induction l with
    | nil => exact fun o ho => ho
    | cons s l ih =>
      rintro o ⟨a, b, rfl⟩
      have c : (sideBySide A B).run (s :: l) (across a b) = (sideBySide A B).run l ((sideBySide A B).does s (across a b)) := List.foldl_cons ..
      obtain ⟨a', b', e⟩ := ih ((sideBySide A B).does s (across a b)) (by
        cases s with
        | inl u => exact ⟨_, _, ((the_members_runs_on_a_pair u.word ([] : List (RMove n))).1 a b).1⟩
        | inr v => exact ⟨_, _, ((the_members_runs_on_a_pair ([] : List (RMove m)) v.word).1 a b).2⟩)
      exact ⟨a', b', c.trans e⟩
  let x₀ : Seen (sideBySide A B) := ⟨(fun _ => true : Outs (m * n)), all_marked_is_tested rfl⟩
  obtain ⟨t, ht⟩ := h
  obtain ⟨s, hs, back⟩ := every_hold_has_a_way_back (sideBySide A B) t.steps t.hold
  obtain ⟨a, b, e⟩ := keeps s (fun _ => true) ⟨fun _ => true, fun _ => false, by
    apply APFSib.K2OnTheOccupant.phases_tell_all; funext i
    obtain ⟨⟨i, j⟩, rfl⟩ := ringAt.surjective i
    rw [a_pair_reads_the_product, phases_all, phases_all, phases_none]; simp⟩
  have r : (sideBySide A B).run t.steps z = fun _ => true := ht
  exact ⟨a, b, by have := back z; rw [r] at this; exact (show _ = z from this).symm.trans e⟩

/-- **so with two rings or more in each, there is a state that they cannot test,** and a rule that all be tested would shut the pair out -/
theorem some_state_is_not (hm : 2 ≤ m) (hn : 2 ≤ n) (A : Context m) (B : Context n) : ∃ z, ¬ Tested (sideBySide A B) z := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  refine ⟨(fun p => decide (p.1 ≠ ringAt (i₁, j₁)) : Outs (m * n)), fun h => ?_⟩
  obtain ⟨a, b, e⟩ := only_pairs_are_tested A B _ h
  have v : ∀ i j, phases (fun p => decide (p.1 ≠ ringAt (i₁, j₁)) : Outs (m * n)) (ringAt (i, j)) = phases a i * phases b j := fun i j => by
    rw [← a_pair_reads_the_product]; exact congrFun (congrArg phases e) _
  have v00 := v i₀ j₀
  have v01 := v i₀ j₁
  have v10 := v i₁ j₀
  have v11 := v i₁ j₁
  have ne0 : i₀ ≠ i₁ := by simp [i₀, i₁]
  have ne1 : j₀ ≠ j₁ := by simp [j₀, j₁]
  simp [phases, ph, ne0, ne1] at v00 v01 v10 v11
  have : (phases a i₀ * phases b j₀) * (phases a i₁ * phases b j₁) = (phases a i₀ * phases b j₁) * (phases a i₁ * phases b j₀) := by ring
  simp only [phases, ph] at this
  rw [← v00, ← v01, ← v10, ← v11] at this
  norm_num at this

end APFSib.ItsOwnStates
