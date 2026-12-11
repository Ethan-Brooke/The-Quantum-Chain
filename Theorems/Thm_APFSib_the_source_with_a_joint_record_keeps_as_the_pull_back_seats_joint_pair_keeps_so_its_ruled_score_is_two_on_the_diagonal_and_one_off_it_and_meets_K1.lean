/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-26; not gated, not reviewed)
name: APFSib_the_source_with_a_joint_record_keeps_as_the_pull_back_seats_joint_pair_keeps_so_its_ruled_score_is_two_on_the_diagonal_and_one_off_it_and_meets_K1
title: The source with a joint record keeps records exactly as the pull-back seat's joint pair does, so its ruled score is two on the diagonal and one off it, and it meets K1's typed conditions
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word to this seat, 2026-11-26, 17:23 Pacific time: "proceed", after this seat's plan of
 17:16 named this as the next step of its work item W2.
 CONSULTED FIRST: this seat's file of 17:16 on the source with a joint record; the pull-back seat's
 Thm_APFPaper5_K1_joint_pair_two_tables and Thm_APFPaper5_K1_party_score_joint_pair (statements) and
 Thm_APFPaper5_K1_party_score (partyScore_book); Def_APFPaper5_K1_SourceScoreAndOwnRecord.
status: SUPPLIED data: three protocols keeping {0}, {1} and all three records. It joins the pull-back
 seat's joint pair, which is a book with no protocols, to source data with protocols: the keeping rule
 that the book writes down is the one these protocols give. The score is ruling B's; the exchange is the
 identity by ruling. No states, no continuations, no alignment; the eight forms are not checked of it.
statement: `the_source_keeps_as_the_joint_pair_keeps`; `the_ruled_score_of_the_source_with_a_joint_record`
 (2, 1, 1, 2); `the_ruled_score_of_the_source_with_a_joint_record_meets_K1`; and the cost of the pair is
 3 where each alone costs 1.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that Paper 5's obligation K1 is discharged.
-/
import Theorems.Thm_APFSib_a_source_with_a_joint_record_one_record_each_holds_the_pair_needs_a_record_neither_needs_alone_and_the_own_record_clause_holds
import Theorems.Thm_APFPaper5_K1_party_score_joint_pair

set_option autoImplicit false
open APFPaper5.K1 APFPaper1.Source
namespace APFSib.JointSource

theorem needs_iff (S : Finset (Fin 2)) (a : Fin 3) :
    a ∈ sourceNeeds kept suff uses S ↔ ∀ i : Fin 2, JointPair.mark i a = true → i ∈ S := by
  constructor
  · intro h i hi
    by_contra hn
    -- the protocol that keeps only the other distinction's record serves S and lacks a
    have hmark : a.val = i.val ∨ a.val = 2 := by simpa [JointPair.mark] using hi
    have key : ∀ d ∈ S, d ≠ i := fun d hd e => hn (e ▸ hd)
    fin_cases i
    · have hs : SourceServes kept suff uses 1 S := (serves_iff 1 S).mpr (by
        intro d hd
        have := key d hd
        fin_cases d
        · exact absurd rfl this
        · simp [kept, recOf])
      have ha := h 1 hs
      fin_cases a <;> simp [kept] at ha hmark
    · have hs : SourceServes kept suff uses 0 S := (serves_iff 0 S).mpr (by
        intro d hd
        have := key d hd
        fin_cases d
        · simp [kept, recOf]
        · exact absurd rfl this)
      have ha := h 0 hs
      fin_cases a <;> simp [kept] at ha hmark
  · intro h p hp
    rw [serves_iff] at hp
    fin_cases a
    · have := hp 0 (h 0 (by decide)); simpa [recOf] using this
    · have := hp 1 (h 1 (by decide)); simpa [recOf] using this
    · have h0 := hp 0 (h 0 (by decide))
      have h1 := hp 1 (h 1 (by decide))
      fin_cases p
      · exact absurd h1 (by simp [kept, recOf])
      · exact absurd h0 (by simp [kept, recOf])
      · trivial

/-- The source keeps a record for a family exactly when the pull-back seat's joint pair does. -/
theorem the_source_keeps_as_the_joint_pair_keeps :
    sourceKeeps kept suff uses (fun i : Fin 2 => i) = keepsB JointPair.mark JointPair.joint := by
  funext S a
  rw [JointPair.keepsB_eq_everyPartyHeld]
  unfold sourceKeeps JointPair.everyPartyHeld
  have himg : S.image (fun i : Fin 2 => i) = S := by ext; simp
  rw [himg]
  by_cases h : ∀ i : Fin 2, JointPair.mark i a = true → i ∈ S
  · rw [@decide_eq_true _ (Classical.propDecidable _) ((needs_iff S a).mpr h), decide_eq_true h]
  · rw [@decide_eq_false _ (Classical.propDecidable _) (fun hh => h ((needs_iff S a).mp hh)),
      decide_eq_false h]

/-- The ruled score of the source with a joint record: two on the diagonal, one off it. -/
theorem the_ruled_score_of_the_source_with_a_joint_record :
    sourcePartyScore JointPair.w kept suff uses (fun i : Fin 2 => i) 0 0 = 2 ∧
      sourcePartyScore JointPair.w kept suff uses (fun i : Fin 2 => i) 0 1 = 1 ∧
      sourcePartyScore JointPair.w kept suff uses (fun i : Fin 2 => i) 1 0 = 1 ∧
      sourcePartyScore JointPair.w kept suff uses (fun i : Fin 2 => i) 1 1 = 2 := by
  unfold sourcePartyScore
  rw [the_source_keeps_as_the_joint_pair_keeps, partyScore_book]
  exact JointPair.recordTable_values

/-- And it meets K1's typed conditions, with the identity exchange. -/
theorem the_ruled_score_of_the_source_with_a_joint_record_meets_K1 :
    IsBilinear (VP := Fin 2 → ℝ) (VE := Fin 2 → ℝ)
        (tableForm (sourcePartyScore JointPair.w kept suff uses (fun i : Fin 2 => i))) ∧
      FaithfulNonnegDiagonal
        (tableForm (sourcePartyScore JointPair.w kept suff uses (fun i : Fin 2 => i)))
        (LinearEquiv.refl ℝ (Fin 2 → ℝ)) := by
  have e : sourcePartyScore JointPair.w kept suff uses (fun i : Fin 2 => i) =
      partyScore JointPair.w (keepsB JointPair.mark JointPair.joint) := by
    unfold sourcePartyScore
    rw [the_source_keeps_as_the_joint_pair_keeps]
  rw [e]
  exact JointPair.partyScore_meets_K1

/-- The pair costs three where each alone costs one: more together than apart. -/
theorem the_pair_costs_three_and_each_alone_one :
    keptCost JointPair.w (sourceKeeps kept suff uses (fun i : Fin 2 => i)) {0} = 1 ∧
      keptCost JointPair.w (sourceKeeps kept suff uses (fun i : Fin 2 => i)) {1} = 1 ∧
      keptCost JointPair.w (sourceKeeps kept suff uses (fun i : Fin 2 => i)) Finset.univ = 3 := by
  rw [the_source_keeps_as_the_joint_pair_keeps]
  obtain ⟨_, h0, h1, h01⟩ := JointPair.keptCost_values
  exact ⟨h0, h1, h01⟩

end APFSib.JointSource
