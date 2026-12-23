/-
name: APFSib_no_rule_that_respects_later_shares_and_names_settles_which_answer_comes_and_an_order_of_likelier_that_meets_the_conditions_is_the_order_of_the_shares
title: No rule that respects later shares and names settles which answer comes, and an order of likelier that meets the conditions is the order of the shares
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, three packets on chance, Closet 81079bedc, 97ebe3d91 and d076520d4, 22 December 2026, on the author's words to him of 16:56, "I do read it that way",
 17:44, "we have that or can prove it - the answer that pays nothing", and 17:55, "derive that answers have chances"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. two_alike, no_fact_settles_which_record: on two rings that read alike, asked which ring, no rule gives just one answer, is alike for trials that agree in all later
    shares, and goes with the names.
 2. an_even_order_counts, an_order_that_counts_the_live: orders of finite sets that treat things alike count them.
 3. likelier_is_the_greater_share_of_records: an order that meets `LikelierOfRecords` is the order of the shares, and theirs meets it.
 4. without_nought_the_bare_count_would_do: without the condition on share nought, one over the number of answers meets the rest.
 5. one_answer_and_its_share: 1 and 3, with the numbers of the theorem before.
note: In 1 a rule that uses more of the history than later shares is left open (Auditor 293). The conditions are hypotheses. Their readings are not ruled, and no probability rule is derived. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_WhatIsAskedOfAtLeastAsLikelyOnGroupsOfAnswers
import Theorems.Thm_APFSib_with_every_record_an_answer_what_each_answer_leaves_is_one_vector_whose_size_is_its_share_and_trials_that_leave_the_same_vectors_agree_in_every_later_question
import Theorems.Thm_APFSib_a_number_for_each_answer_of_a_trial_with_every_record_kept_that_meets_six_conditions_is_the_answers_share_and_the_shares_meet_them
import Definitions.Def_APFSib_ATrialWithEveryRecordKeptWhatIsAskedAfterAnAnswerAndWhenLaterQuestionsAgreeAnswerByAnswer
import Definitions.Def_APFSib_OneAskingAfterAnotherAMemberHeldBesideAndWhatIsAskedOfChancesOfRecords

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

variable {k j : ℕ} (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

include heps hT in
/-- Two rings that read alike, and the asking which ring, each answer put to the first ring afterwards. -/
theorem two_alike : ∃ W : Full eps (T 2) 2, NothingLaterTells eps (T 2) (W.named eps (T 2) (Equiv.swap 0 1)) W (ones 2 (by norm_num)) (ones 2 (by norm_num)) ∧
    ∀ o, W.of eps (T 2) (ones 2 (by norm_num)) o = 1 / 2 := by
  obtain ⟨L, hL, S, hS⟩ := branches_that_do (n := 2) (fun o : Fin 2 => Matrix.single 0 o (1 : ℂ)) fun o a b => by
    rw [Matrix.single_apply]; split_ifs; exacts [ratParts.one_mem, ratParts.zero_mem]
  have keep : ∑ o, (does L (S o))ᴴ * does L (S o) = 1 := by
    simp only [hS]; ext a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]
  let W : Full eps (T 2) 2 := ⟨L, S, hL, (all_iff eps heps (T 2) (hT 2) L hL S).2 keep⟩
  have left : ∀ o, does W.L (W.S o) *ᵥ famNum (ones 2 (by norm_num)).1 = Pi.single 0 1 := fun o => by
    show does L (S o) *ᵥ _ = _
    rw [hS, ones_num]; ext a; fin_cases a <;> fin_cases o <;> simp [mulVec, dotProduct, Matrix.single_apply]
  refine ⟨W, nothing_later_tells eps heps (T 2) (hT 2) _ _ _ fun o => (left _).trans (left o).symm, fun o => ?_⟩
  rw [of_vec eps heps (T 2) (hT 2), left, ones_num]
  simp [dotProduct]

include heps hT in
/-- **32. Which answer comes is settled by no fact beforehand.** A rule that settled it would be a fact of the trial, so by B01
trials that nothing later tells apart would have it alike; by it exactly one answer would come; and it would not hang on names. There
is no such rule. -/
theorem no_fact_settles_which_record (comes : ∀ g : ℕ, Prep g → Full eps (T g) 2 → Fin 2 → Prop)
    (whole : ∀ g P P' (M M' : Full eps (T g) 2), NothingLaterTells eps (T g) M M' P P' → comes g P M = comes g P' M')
    (names : ∀ g P (M : Full eps (T g) 2) (s : Equiv.Perm (Fin 2)) o, comes g P (M.named eps (T g) s) o ↔ comes g P M (s o))
    (one : ∀ g P M, ∃! o, comes g P M o) : False := by
  obtain ⟨W, hW, -⟩ := two_alike eps heps T hT
  obtain ⟨o, ho, u⟩ := one 2 (ones 2 (by norm_num)) W
  have a := names 2 (ones 2 (by norm_num)) W (Equiv.swap 0 1) (Equiv.swap 0 1 o)
  rw [whole _ _ _ _ _ hW, Equiv.swap_apply_self] at a
  have := u _ (a.2 ho)
  revert this; fin_cases o <;> simp

section counting

variable {α : Type*} [Fintype α] [DecidableEq α] (R : Finset α → Finset α → Prop)

/-- An order of finite groups that treats all things alike is the order of their numbers. -/
theorem an_even_order_counts (total : ∀ A B, R A B ∨ R B A) (trans : ∀ A B C, R A B → R B C → R A C)
    (common : ∀ A B C, Disjoint A C → Disjoint B C → (R (A ∪ C) (B ∪ C) ↔ R A B)) (sure : ¬R ∅ Finset.univ)
    (even : ∀ x y : α, R {x} {y}) (A B : Finset α) : R A B ↔ B.card ≤ A.card := by
  have refl : ∀ A, R A A := fun A => (total A A).elim id id
  have single : ∀ x, ¬R ∅ {x} := fun x h => sure (by
    have : ∀ S : Finset α, R ∅ S := fun S => by
      induction S using Finset.induction_on with
      | empty => exact refl _
      | insert y S hy ih =>
          refine trans _ _ _ ih ?_
          have := (common ∅ {y} S (Finset.disjoint_empty_left _) (Finset.disjoint_singleton_left.2 hy)).2 (trans _ _ _ h (even x y))
          rwa [Finset.empty_union, ← Finset.insert_eq] at this
    exact this _)
  have none : ∀ A, R A ∅ := fun A => by
    induction A using Finset.induction_on with
    | empty => exact refl _
    | insert y S hy ih =>
        refine trans _ _ _ ?_ ih
        have := (common {y} ∅ S (Finset.disjoint_singleton_left.2 hy) (Finset.disjoint_empty_left _)).2 ((total {y} ∅).resolve_right (single y))
        rwa [Finset.empty_union, ← Finset.insert_eq] at this
  have more : ∀ A B, B ⊆ A → R A B := fun A B h => by
    have := (common (A \ B) ∅ B Finset.sdiff_disjoint (Finset.disjoint_empty_left _)).2 (none _)
    rwa [Finset.sdiff_union_of_subset h, Finset.empty_union] at this
  have equal : ∀ d : ℕ, ∀ A B : Finset α, (A \ B).card = d → A.card = B.card → R A B := by
    intro d
    induction d with
    | zero =>
        intro A B h c
        have : A ⊆ B := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 h)
        rw [Finset.eq_of_subset_of_card_le this c.ge]; exact refl _
    | succ d ih =>
        intro A B h c
        obtain ⟨x, hx⟩ := Finset.card_pos.1 (by rw [h]; exact Nat.succ_pos d)
        have hx' := Finset.mem_sdiff.1 hx
        have h' : (B \ A).card = d + 1 := by
          have a := Finset.card_sdiff_add_card_inter A B
          have b := Finset.card_sdiff_add_card_inter B A
          rw [Finset.inter_comm B A] at b; omega
        obtain ⟨y, hy⟩ := Finset.card_pos.1 (by rw [h']; exact Nat.succ_pos d)
        have hy' := Finset.mem_sdiff.1 hy
        have ne : y ∉ A.erase x := fun m => hy'.2 (Finset.mem_of_mem_erase m)
        have step : R A (insert y (A.erase x)) := by
          have := (common {x} {y} (A.erase x) (Finset.disjoint_singleton_left.2 (Finset.notMem_erase x A)) (Finset.disjoint_singleton_left.2 ne)).2 (even x y)
          rwa [← Finset.insert_eq, ← Finset.insert_eq, Finset.insert_erase hx'.1] at this
        refine trans _ _ _ step (ih _ _ ?_ ?_)
        · have : insert y (A.erase x) \ B = (A \ B).erase x := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨a, b⟩, c⟩
              · exact absurd hy'.1 c
              · exact ⟨a, b, c⟩
            · rintro ⟨a, b, c⟩; exact ⟨Or.inr ⟨a, b⟩, c⟩
          rw [this, Finset.card_erase_of_mem hx, h]; rfl
        · rw [Finset.card_insert_of_notMem ne, Finset.card_erase_of_mem hx'.1, ← c]
          have := Finset.card_pos.2 ⟨x, hx'.1⟩; omega
  constructor
  · intro h
    by_contra lt
    obtain ⟨C, hC, cC⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt (not_le.1 lt))
    obtain ⟨y, hy⟩ := Finset.card_pos.1 (show 0 < (B \ C).card by rw [Finset.card_sdiff_of_subset hC]; omega)
    have a : R C B := trans _ _ _ (equal _ C A rfl cC) h
    have b : R ∅ (B \ C) := (common ∅ (B \ C) C (Finset.disjoint_empty_left _) Finset.sdiff_disjoint).1 (by
      rwa [Finset.empty_union, Finset.sdiff_union_of_subset hC])
    exact single y (trans _ _ _ b (more _ _ (Finset.singleton_subset_iff.2 hy)))
  · intro h
    obtain ⟨C, hC, cC⟩ := Finset.exists_subset_card_eq h
    exact trans _ _ _ (more _ _ hC) (equal _ C B rfl cC)

/-- And so when some things count for nothing. -/
theorem an_order_that_counts_the_live (total : ∀ A B, R A B ∨ R B A) (trans : ∀ A B C, R A B → R B C → R A C)
    (common : ∀ A B C, Disjoint A C → Disjoint B C → (R (A ∪ C) (B ∪ C) ↔ R A B)) (sure : ¬R ∅ Finset.univ) (live : Finset α)
    (dead : ∀ x, x ∉ live → R ∅ {x} ∧ R {x} ∅) (even : ∀ x ∈ live, ∀ y ∈ live, R {x} {y}) (A B : Finset α) :
    R A B ↔ (B ∩ live).card ≤ (A ∩ live).card := by
  have refl : ∀ A, R A A := fun A => (total A A).elim id id
  have drop : ∀ S A : Finset α, Disjoint S live → Disjoint A S → R (A ∪ S) A ∧ R A (A ∪ S) := by
    intro S A
    induction S using Finset.induction_on with
    | empty => intro _ _; rw [Finset.union_empty]; exact ⟨refl _, refl _⟩
    | insert y S hy ih =>
        intro a b
        have a' := Finset.disjoint_insert_left.1 a
        have b' := Finset.disjoint_insert_right.1 b
        have i := ih a'.2 b'.2
        have hy' : y ∉ A ∪ S := fun h => (Finset.mem_union.1 h).elim b'.1 hy
        have e : A ∪ insert y S = {y} ∪ (A ∪ S) := by rw [Finset.union_insert, Finset.insert_eq]
        have u := common {y} ∅ (A ∪ S) (Finset.disjoint_singleton_left.2 hy') (Finset.disjoint_empty_left _)
        have v := common ∅ {y} (A ∪ S) (Finset.disjoint_empty_left _) (Finset.disjoint_singleton_left.2 hy')
        rw [Finset.empty_union] at u v
        rw [e]
        exact ⟨trans _ _ _ (u.2 (dead y a'.1).2) i.1, trans _ _ _ i.2 (v.2 (dead y a'.1).1)⟩
  have cut : ∀ A : Finset α, R A (A ∩ live) ∧ R (A ∩ live) A := fun A => by
    have := drop (A \ live) (A ∩ live) Finset.sdiff_disjoint (Finset.disjoint_left.2 fun x h h' => (Finset.mem_sdiff.1 h').2 (Finset.mem_inter.1 h).2)
    rwa [Finset.union_comm, Finset.sdiff_union_inter] at this
  let up : Finset live → Finset α := fun S => S.map (Function.Embedding.subtype _)
  have key := an_even_order_counts (fun S S' : Finset live => R (up S) (up S')) (fun _ _ => total _ _) (fun _ _ _ => trans _ _ _)
    (fun S S' S'' a b => by
      simp only [up, Finset.map_union]
      exact common _ _ _ ((Finset.disjoint_map _).2 a) ((Finset.disjoint_map _).2 b))
    (fun h => sure (by
      have e : up Finset.univ = Finset.univ ∩ live := by ext x; simp [up]
      rw [e] at h
      simp only [up, Finset.map_empty] at h
      exact trans _ _ _ h (cut _).2))
    (fun x y => by simp only [up, Finset.map_singleton]; exact even _ x.2 _ y.2)
  have low : ∀ A : Finset α, up (A.subtype (· ∈ live)) = A ∩ live := fun A => by ext x; simp [up]
  have num : ∀ A : Finset α, (A.subtype (· ∈ live)).card = (A ∩ live).card := fun A => by rw [← low A, Finset.card_map]
  have := key (A.subtype (· ∈ live)) (B.subtype (· ∈ live))
  rw [num, num] at this
  simp only [low] at this
  rw [← this]
  exact ⟨fun h => trans _ _ _ (trans _ _ _ (cut A).2 h) (cut B).1, fun h => trans _ _ _ (trans _ _ _ (cut A).1 h) (cut B).2⟩

end counting

/-- **33. It can only be the order of the shares.** -/
theorem likelier_is_the_greater_share_of_records (R : ∀ k g : ℕ, Prep g → Full eps (T g) k → Finset (Fin k) → Finset (Fin k) → Prop)
    (h : LikelierOfRecords eps heps T hT R) (k g : ℕ) (P : Prep g) (M : Full eps (T g) k) (A B : Finset (Fin k)) :
    R k g P M A B ↔ ∑ o ∈ B, M.of eps (T g) P o ≤ ∑ o ∈ A, M.of eps (T g) P o := by
  classical
  obtain ⟨m, hm, j, L, live, c, u, c1, sh, even⟩ := evened_out eps heps T hT P M
  let M' := M.alongside eps heps T hT m
  let P' := besideIt P (ones m hm)
  let N := M'.andThen eps heps (T (g * m)) (hT _) L
  let Λ : Finset (Fin (k * j)) := Finset.univ.filter fun z => (finProdFinEquiv.symm z).2 ∈ live (finProdFinEquiv.symm z).1
  have c0 : (0 : ℝ) < c := by exact_mod_cast c1
  have ev : ∀ x ∈ Λ, ∀ y ∈ Λ, R (k * j) (g * m) P' N {x} {y} := fun x hx y hy => by
    have a := h.whole _ _ _ _ _ _ (names_change_unseen eps heps T hT P' M' L live u even x y (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2)
    refine (h.total _ _ P' N {x} {y}).elim id fun b => ?_
    have := (h.names _ _ P' N (Equiv.swap x y) {x} {y}).2 (by simpa using b)
    rwa [a] at this
  have de : ∀ z, z ∉ Λ → R (k * j) (g * m) P' N ∅ {z} ∧ R (k * j) (g * m) P' N {z} ∅ := fun z hz => by
    refine h.nought _ _ _ _ _ ?_
    have := pays_nothing eps heps T hT P' M' L (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2 (by
      rw [even, if_neg fun q => hz (Finset.mem_filter.2 ⟨Finset.mem_univ _, q⟩)])
    rwa [Prod.mk.eta, Equiv.apply_symm_apply] at this
  have count : ∀ A : Finset (Fin k), ∑ o ∈ A, M.of eps (T g) P o = ((under (j := j) A ∩ Λ).card : ℝ) / c := fun A => by
    simp only [sh]
    rw [← Finset.sum_div, ← Nat.cast_sum]
    congr 2
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => finProdFinEquiv (p.1, p.2)) (fun p hp => ?_) (fun p _ q _ e => ?_) fun z hz => ?_
    · have := Finset.mem_sigma.1 hp
      refine Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      · rw [Equiv.symm_apply_apply]; exact this.1
      · rw [Equiv.symm_apply_apply]; exact this.2
    · have := finProdFinEquiv.injective e; cases p; cases q; simp_all
    · have := Finset.mem_inter.1 hz
      exact ⟨⟨(finProdFinEquiv.symm z).1, (finProdFinEquiv.symm z).2⟩, Finset.mem_sigma.2 ⟨(Finset.mem_filter.1 this.1).2, (Finset.mem_filter.1 this.2).2⟩, by rw [Prod.mk.eta, Equiv.apply_symm_apply]⟩
  rw [← h.beside k g m P (ones m hm) M, h.stays _ _ _ _ _ L,
    an_order_that_counts_the_live (R (k * j) (g * m) P' N) (h.total _ _ _ _) (h.trans _ _ _ _) (h.common _ _ _ _) (h.sure _ _ _ _) Λ de ev, count, count,
    div_le_div_iff_of_pos_right c0, Nat.cast_le]

/-- **And the order of the shares will do,** so what is asked in 33 is met. -/
theorem the_order_of_the_shares_is_such_an_order : LikelierOfRecords eps heps T hT fun _ g P M A B => ∑ o ∈ B, M.of eps (T g) P o ≤ ∑ o ∈ A, M.of eps (T g) P o where
  whole k g P P' M M' h := by rw [(the_shares_are_chances_of_records eps heps T hT).whole k g P P' M M' h]
  stays k j g P M L A B := by
    have : ∀ A : Finset (Fin k), ∑ z ∈ under (j := j) A, (M.andThen eps heps (T g) (hT g) L).of eps (T g) P z = ∑ o ∈ A, M.of eps (T g) P o := fun A => by
      rw [under, Finset.sum_filter, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A)]
      simp only [Equiv.symm_apply_apply]
      rw [Finset.sum_eq_zero (s := Finset.univ.filter fun o => ¬o ∈ A) fun o ho => by simp [(Finset.mem_filter.1 ho).2], add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun o ho => ?_
      simp only [if_pos ho]
      exact ((the_shares_are_chances_of_records eps heps T hT).stays k j g P M L o).symm
    rw [this, this]
  beside k g m P Q M := by rw [(the_shares_are_chances_of_records eps heps T hT).beside k g m P Q M]
  names k g P M s A B := by rw [Finset.sum_map, Finset.sum_map]; rfl
  nought k g P M o h := by simp [h]
  total _ _ _ _ _ _ := le_total _ _
  trans _ _ _ _ _ _ _ a b := b.trans a
  common _ _ _ _ A B C a b := by rw [Finset.sum_union a, Finset.sum_union b]; exact add_le_add_iff_right _
  sure _ g P M := by rw [Finset.sum_empty, not_le, show ∑ o, M.of eps (T g) P o = 1 from M.all (alone P)]; exact one_pos

/-- **34. The clause `nought` is needed.** Give every answer of a trial one chance, whatever its share: one over the number of answers.
That meets all else that is asked of chances. -/
theorem without_nought_the_bare_count_would_do :
    let chance : ∀ k g : ℕ, Prep g → Full eps (T g) k → Fin k → ℝ := fun k _ _ _ _ => 1 / k
    (∀ k g P P' (M M' : Full eps (T g) k), NothingLaterTells eps (T g) M M' P P' → chance k g P M = chance k g P' M') ∧
    (∀ k j g P (M : Full eps (T g) k) (R : Later eps (T g) k j) o, chance k g P M o = ∑ x, chance (k * j) g P (M.andThen eps heps (T g) (hT g) R) (finProdFinEquiv (o, x))) ∧
    (∀ k g m (P : Prep g) (Q : Prep m) (M : Full eps (T g) k), chance k (g * m) (besideIt P Q) (M.alongside eps heps T hT m) = chance k g P M) ∧
    (∀ k g P (M : Full eps (T g) k) (s : Equiv.Perm (Fin k)) o, chance k g P (M.named eps (T g) s) o = chance k g P M (s o)) ∧
    ∀ k g P (M : Full eps (T g) k), ∑ o, chance k g P M o = 1 := by
  refine ⟨fun _ _ _ _ _ _ _ => rfl, fun k j g P M R o => ?_, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun k g P M => ?_⟩
  · have j0 : (j : ℝ) ≠ 0 := fun z => by
      have j0 : j = 0 := by exact_mod_cast z
      subst j0
      have := R.all o (alone P)
      simp at this
    show (1 : ℝ) / k = ∑ _x : Fin j, 1 / ((k * j : ℕ) : ℝ)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast
    by_cases k0 : (k : ℝ) = 0
    · rw [k0]; simp
    · field_simp
  · have k0 : (k : ℝ) ≠ 0 := fun z => by
      have k0 : k = 0 := by exact_mod_cast z
      subst k0
      have := M.all (alone P)
      simp at this
    show ∑ _o : Fin k, (1 : ℝ) / k = 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- **35. All of it together.** (i) No fact settles beforehand which answer comes. (ii) If one group of answers may be called at least as
likely as another, that is the order of their shares. (iii) If answers have chances, the chance of an answer is the trace rule. -/
theorem one_answer_and_its_share :
    (¬∃ comes : ∀ g : ℕ, Prep g → Full eps (T g) 2 → Fin 2 → Prop,
      (∀ g P P' (M M' : Full eps (T g) 2), NothingLaterTells eps (T g) M M' P P' → comes g P M = comes g P' M') ∧
      (∀ g P (M : Full eps (T g) 2) (s : Equiv.Perm (Fin 2)) o, comes g P (M.named eps (T g) s) o ↔ comes g P M (s o)) ∧ ∀ g P M, ∃! o, comes g P M o) ∧
    (∀ R, LikelierOfRecords eps heps T hT R → ∀ k g P (M : Full eps (T g) k) A B, R k g P M A B ↔ ∑ o ∈ B, M.of eps (T g) P o ≤ ∑ o ∈ A, M.of eps (T g) P o) ∧
    ∀ chance, ChancesOfRecords eps heps T hT chance ↔ ∀ k g P (M : Full eps (T g) k) o, chance k g P M o = (rho (alone P).1 * backOf 1 M.L [M.S o]).trace.re := by
  have e : ∀ k g (P : Prep g) (M : Full eps (T g) k) o, M.of eps (T g) P o = (rho (alone P).1 * backOf 1 M.L [M.S o]).trace.re := fun k g P M o =>
    (the_share_is_a_trace eps heps (T g) (hT g) 1 M.L le_rfl M.hL _ (alone P)).1
  refine ⟨fun ⟨c, a, b, d⟩ => no_fact_settles_which_record eps heps T hT c a b d, fun R h => likelier_is_the_greater_share_of_records eps heps T hT R h,
    fun chance => ⟨fun h k g P M o => (the_chance_of_a_record_is_its_share eps heps T hT chance h k g P M o).trans (e k g P M o), fun h => ?_⟩⟩
  have : chance = fun _ g P M => M.of eps (T g) P := by funext k g P M o; rw [h, e]
  rw [this]; exact the_shares_are_chances_of_records eps heps T hT

end APFSib.ClosingOnTheOccupant
