/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFB05_free_where_novel
title: Under the candidate clause every combination of sides is held along a chain of new distinctions; a distinction and its other reading have no joint side under B02; World T fails the candidate clause
inputs_revision: 2026-11-14.1
revision_note: pass 37. The conditional clause here was a candidate and was never adopted; the unconditioned
 sentence entered B02 at inputs revision 2026-11-14.1. APFB02.no_joint_side_with_other_reading, proved here,
 is the correction of pass 36 and stands.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's question of 2026-11-14 02:38 HST. Def_APFB05_FreeWhereNovel. FOUNDATION_INPUTS B02 in
 declared form. Thm_APFPaper5_Worlds_tied_pair. Thm_APFB05_novel_chain_stagewise (the same staging of a chain).
consumes_inputs: B02 (APFB02.B02SourceMeaning) as a hypothesis in the second theorem. None in the others.
statement: (APFB05.every_side_along_a_novel_chain) let a family be built from the empty family by adding one
 distinction at a time, each new over the family before it. Under the candidate clause, every combination of
 sides of the final family is held by some state.
 (APFB02.no_joint_side_with_other_reading) under B02 the reading "d on its true side and d on its false
 side" is not in the domain of distinctions, for any d.
 (APFPaper5.Worlds.world_T_not_free_where_novel) World T, which meets the eight declared forms, fails the
 candidate clause: dHigh is new over dLow and takes only one side where dLow is false.
reading: the sentence of pass 36 ("a joint side of several distinctions is itself a distinction"), read for
 every family, cannot stand beside B02: the family made of a distinction and its other reading has a joint
 side that is never true. The candidate clause speaks of one new distinction over a family and has no such
 clash.
not_claimed: that the candidate clause is an input or should be; that "new" must be B05's support novelty.
-/
import Definitions.Def_APFB05_FreeWhereNovel
import Definitions.Def_APF_B02_DeclaredInput
import Theorems.Thm_APFPaper5_Worlds_tied_pair

set_option autoImplicit false

theorem APFB05.every_side_along_a_novel_chain {X D : Type*} [DecidableEq D] [Nonempty X]
    (novel : Finset D → D → Prop) (reads : D → X → Bool)
    (hfree : APFB05.FreeWhereNovel novel reads)
    (n : ℕ) (S : ℕ → Finset D) (d : ℕ → D) (h0 : S 0 = ∅)
    (hstep : ∀ i < n, S (i + 1) = insert (d i) (S i))
    (hnovel : ∀ i < n, novel (S i) (d i)) (v : D → Bool) :
    ∃ x : X, ∀ e ∈ S n, reads e x = v e := by
  have key : ∀ k : ℕ, k ≤ n → ∃ x : X, ∀ e ∈ S k, reads e x = v e := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨x⟩ := ‹Nonempty X›
      refine ⟨x, fun e he => ?_⟩
      rw [h0] at he
      exact absurd he (by simp)
    | succ m ih =>
      intro hm
      have hlt : m < n := hm
      obtain ⟨x, hx⟩ := ih (Nat.le_of_lt hlt)
      obtain ⟨⟨y, hy1, hy2⟩, ⟨z, hz1, hz2⟩⟩ := hfree (S m) (d m) (hnovel m hlt) x
      rw [hstep m hlt]
      cases hv : v (d m)
      · refine ⟨z, fun e he => ?_⟩
        rcases Finset.mem_insert.mp he with h | h
        · rw [h, hz2, hv]
        · rw [hz1 e h, hx e h]
      · refine ⟨y, fun e he => ?_⟩
        rcases Finset.mem_insert.mp he with h | h
        · rw [h, hy2, hv]
        · rw [hy1 e h, hx e h]
  exact key n (le_refl n)

theorem APFB02.no_joint_side_with_other_reading {Context : Type*} {X Q P Record : Context → Type*}
    (Cont : (g : Context) → X g → Q g → Prop)
    (Delta : (g : Context) → (X g → Bool) → Prop)
    (maintained : (g : Context) → P g → Record g → Prop)
    (sufficient : (g : Context) → P g → (Record g → Prop) →
      {d : X g → Bool // Delta g d} → Prop)
    (usesToRealize : (g : Context) → P g →
      {d : X g → Bool // Delta g d} → (Record g → Prop) → Prop)
    (hB02 : APFB02.B02SourceMeaning Cont Delta maintained sufficient usesToRealize)
    (g : Context) (d0 : X g → Bool) : ¬ Delta g (fun x => d0 x && !(d0 x)) := by
  intro h
  obtain ⟨_, ⟨x, y, hxy⟩, _⟩ := hB02 g ⟨_, h⟩
  apply hxy
  show (d0 x && !(d0 x)) = (d0 y && !(d0 y))
  cases d0 x <;> cases d0 y <;> rfl

theorem APFPaper5.Worlds.world_T_not_free_where_novel :
    ¬ APFB05.FreeWhereNovel
      (APFPaper1.Source.supportNovel (APFPaper5.Worlds.wholeRes3 ()) (APFPaper5.Worlds.calib3 ())
        (APFPaper5.Worlds.maint3 ()) (APFPaper5.Worlds.suff3 ()) (APFPaper5.Worlds.uses3 ()))
      (fun (d : APFPaper5.Worlds.Dist3) (x : Fin 3) => d.val x) := by
  intro h
  obtain ⟨⟨y, hy1, hy2⟩, _⟩ := h _ _ APFPaper5.Worlds.world_T_second_is_novel (0 : Fin 3)
  refine APFPaper5.Worlds.world_T_tied ⟨y, ?_, hy2⟩
  exact (hy1 _ (Finset.mem_singleton_self _)).trans (by decide)
