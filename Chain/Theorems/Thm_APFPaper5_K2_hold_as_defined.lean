/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-16; not
 gated, not reviewed, not released, not bundled, not built in the ledger repo, not built on the build
 machine)
name: APFPaper5_K2_hold_as_defined
title: For a hold as defined: doing nothing is a hold and holds compose; a hold draws nothing; with B02's second sentence it leaves B02 true, and that is exactly what its rearrangement being one-to-one says; and it keeps K1's ledger
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
ruling: the author, 2026-11-16 15:09 HST, call 8 of the afternoon tee-up
 (RULING_calls_5_to_12_as_advised_2026-11-16). Def_APFPaper5_K2_Hold.
source: CONSULTED FIRST. Paper 5 Supplement v7.33:396-420 (the score with a process in the channel;
 orientation closure), 3042-3048 (K2). The builder seat's Def_APFB02_HoldOnDistinctions (NothingDrawn,
 StillHeldAfter: the two hold readings ruled 2026-11-14 11:33 HST) and Def_APFB02_EachTakesBothSides
 (EveryCombinationHeld: B02's second sentence, in the inputs since revision 2026-11-14.1). This seat's
 Thm_APFPaper5_K2_hold_score (rearrangesFamily_id, rearrangesFamily_comp, nothingDrawn_of_rearranges),
 Thm_APFPaper5_K2_holds_keep_table (keepsTable_id, keepsTable_comp, hold_keeping_table_package) and
 Thm_APFPaper5_K2_hold_words (rearrangement_unique). Codebank: apf/hold_cost_dominance.py (the hold as a
 co-present coherent survey with zero booking until the single commit) and
 apf/commutative_no_unresolved_hold.py (in a commutative algebra the off-diagonal hold content of a state
 is invisible to every observable of the algebra). The codebank's hold is a maintained unresolved hold of
 alternatives; nothing in the codebank types a hold as a rearrangement of distinctions, and nothing here
 identifies the two.
consumes_inputs: B02's second sentence, in stillHeldAfter_of_rearranges_perm and stillHeldAfter_of_isHold,
 as the hypothesis EveryCombinationHeld. The other theorems use no declared input.
theorems:
 - (isHold_id, isHold_comp) doing nothing is a hold; two holds one after the other are a hold, with the two
   rearrangements composed.
 - (nothingDrawn_of_isHold) a hold of all the distinctions of a region draws nothing: the first reading of
   2026-11-14.
 - (stillHeldAfter_of_rearranges_perm, stillHeldAfter_of_isHold) where every combination of sides is held,
   a rearrangement by a permutation leaves every combination of sides held: the second reading of
   2026-11-14, now a theorem from B02's second sentence.
 - (injective_of_rearranges_stillHeldAfter) conversely, a rearrangement that leaves every combination of
   sides held is one-to-one. So on a finite list, "B02 is still true after a hold" and "the rearrangement
   is a permutation" say the same.
 - (isHold_keeps_ledger) for a symmetric table with a faithful nonnegative diagonal, a hold satisfies
   HoldKeepsLedger: it keeps K1's form, its score is K1's form with the inverse on the test side,
   reversing the two ends with the inverse in the channel gives the same score, and it keeps the cost of
   every class.
not claimed:
 - That any word of any world runs as a hold, other than the empty word. That the holds of this seat's
   moving and shared worlds keep K1's table: by inspection they should, and it is not typed.
 - That the reverse of a hold is an admitted word.
 - Anything about what is not recorded, about tests, or about K3.
 - No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
   is derived.
axioms: within propext, Classical.choice, Quot.sound. No sorry.
-/
import Definitions.Def_APFPaper5_K2_Hold
import Definitions.Def_APFB02_EachTakesBothSides
import Definitions.Def_APFB02_HoldOnDistinctions
import Theorems.Thm_APFPaper5_K2_hold_score
import Theorems.Thm_APFPaper5_K2_holds_keep_table
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open APFPaper5.K1

namespace APFPaper5.K2

universe uI uX uD
variable {ι : Type uI}

/-! ### Doing nothing, and one hold after another -/

/-- Doing nothing is a hold. -/
theorem isHold_id {X : Type uX} {D : Type uD} (reads : D → X → Bool) (dist : ι → D)
    (G : ι → ι → ℝ) : IsHold reads dist G id (Equiv.refl ι) (fun _ => false) :=
  ⟨rearrangesFamily_id reads dist, keepsTable_id G⟩

/-- Two holds, one after the other, are a hold, with the two rearrangements composed. -/
theorem isHold_comp {X : Type uX} {D : Type uD} (reads : D → X → Bool) (dist : ι → D)
    (G : ι → ι → ℝ) (h₁ h₂ : X → X) (s₁ s₂ : Equiv.Perm ι) (f₁ f₂ : ι → Bool)
    (hh₁ : IsHold reads dist G h₁ s₁ f₁) (hh₂ : IsHold reads dist G h₂ s₂ f₂) :
    IsHold reads dist G (h₂ ∘ h₁) (s₂.trans s₁) (fun i => xor (f₂ i) (f₁ (s₂ i))) :=
  ⟨rearrangesFamily_comp reads dist h₁ h₂ s₁ s₂ f₁ f₂ hh₁.1 hh₂.1,
    keepsTable_comp G s₁ s₂ hh₁.2 hh₂.2⟩

/-! ### The two readings of 2026-11-14 -/

/-- A hold of all the distinctions of a region draws nothing. -/
theorem nothingDrawn_of_isHold {X : Type uX} {D : Type uD} (reads : D → X → Bool) (G : D → D → ℝ)
    (h : X → X) (sigma : Equiv.Perm D) (flip : D → Bool)
    (hh : IsHold reads id G h sigma flip) : APFB02.NothingDrawn reads h :=
  nothingDrawn_of_rearranges reads h (sigma : D → D) flip hh.1

/-- Where every combination of sides is held, a rearrangement by a permutation leaves every combination
of sides held. -/
theorem stillHeldAfter_of_rearranges_perm {X : Type uX} {D : Type uD} (reads : D → X → Bool)
    (h : X → X) (sigma : Equiv.Perm D) (flip : D → Bool)
    (r : RearrangesFamily reads id h (sigma : D → D) flip)
    (hall : APFB02.EveryCombinationHeld reads) : APFB02.StillHeldAfter reads h := by
  classical
  unfold APFB02.StillHeldAfter APFB02.EveryCombinationHeld
  intro S v
  obtain ⟨x, hx⟩ := hall (S.image sigma) (fun d => xor (flip (sigma.symm d)) (v (sigma.symm d)))
  refine ⟨x, fun e he => ?_⟩
  show reads e (h x) = v e
  have h1 : reads e (h x) = xor (flip e) (reads (sigma e) x) := r e x
  have h2 := hx (sigma e) (Finset.mem_image_of_mem sigma he)
  rw [Equiv.symm_apply_apply] at h2
  rw [h1, h2]
  generalize flip e = a
  generalize v e = b
  cases a <;> cases b <;> rfl

/-- So, with B02's second sentence, a hold of all the distinctions of a region leaves B02's second
sentence true. -/
theorem stillHeldAfter_of_isHold {X : Type uX} {D : Type uD} (reads : D → X → Bool) (G : D → D → ℝ)
    (h : X → X) (sigma : Equiv.Perm D) (flip : D → Bool)
    (hh : IsHold reads id G h sigma flip) (hall : APFB02.EveryCombinationHeld reads) :
    APFB02.StillHeldAfter reads h :=
  stillHeldAfter_of_rearranges_perm reads h sigma flip hh.1 hall

/-- Conversely: a rearrangement that leaves every combination of sides held is one-to-one. -/
theorem injective_of_rearranges_stillHeldAfter {X : Type uX} {D : Type uD} (reads : D → X → Bool)
    (h : X → X) (sigma : D → D) (flip : D → Bool) (r : RearrangesFamily reads id h sigma flip)
    (hstill : APFB02.StillHeldAfter reads h) : Function.Injective sigma := by
  classical
  intro a b hab
  by_contra hne
  obtain ⟨x, hx⟩ := hstill {a, b} (fun d => if d = a then false else !(xor (flip a) (flip b)))
  have hba : b ≠ a := fun e => hne e.symm
  have ha : reads a (h x) = false := by
    have h0 := hx a (by simp)
    simpa [APFB02.readsAfter] using h0
  have hb : reads b (h x) = !(xor (flip a) (flip b)) := by
    have h0 := hx b (by simp)
    simpa [APFB02.readsAfter, hba] using h0
  have ra : reads a (h x) = xor (flip a) (reads (sigma a) x) := r a x
  have rb : reads b (h x) = xor (flip b) (reads (sigma b) x) := r b x
  rw [← hab] at rb
  rw [ra] at ha
  rw [rb] at hb
  generalize flip a = fa at ha hb
  generalize flip b = fb at ha hb
  generalize reads (sigma a) x = c at ha hb
  cases fa <;> cases fb <;> cases c <;> simp at ha hb

/-! ### What a hold keeps -/

section
variable [Fintype ι]

/-- For a symmetric table with a faithful nonnegative diagonal, a hold keeps K1's ledger. -/
theorem isHold_keeps_ledger {X : Type uX} {D : Type uD} (reads : D → X → Bool) (dist : ι → D)
    (G : ι → ι → ℝ) (hG : ∀ i j, G i j = G j i)
    (hf : FaithfulNonnegDiagonal (VP := ι → ℝ) (VE := ι → ℝ) (tableForm G)
      (LinearEquiv.refl ℝ (ι → ℝ)))
    (h : X → X) (sigma : Equiv.Perm ι) (flip : ι → Bool) (hh : IsHold reads dist G h sigma flip) :
    HoldKeepsLedger G sigma :=
  hold_keeping_table_package G hG hf sigma hh.2

end

end APFPaper5.K2
