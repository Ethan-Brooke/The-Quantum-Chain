/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-14; not
 gated, not reviewed, not released, not built in the ledger repo)
name: APFPaper1_Cont_sum_keep_worlds
title: The clauses SUM, KEEP, AFTER and CAPACITY hold together in a supplied world of the eight declared forms; the spike world admits no SUM with KEEP, and the warm-up world no SUM with KEEP and AFTER
inputs_revision: 2026-11-14.1 (the eight declared forms as encoded; B02 also in the builder seat's proposed
 form, see Thm_APFB06_worlds_meet_B02_r2 and Thm_APFPaper1_Cont_load_worlds)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Thm_APFPaper1_Cont_prefix_from_sum_and_keep (the clauses and what they give).
 Thm_APFB06_bridge_independence_eight (the bridge world). Thm_APFPaper1_Cont_load_worlds (the spike and
 warm-up worlds). Paper 1 Supplement v9.28:1231, 3301.
consumes_inputs: none as hypotheses. Declared forms are PROVED of supplied data, which certifies nothing
 about the physical inputs.
statement: (APFB06.BridgeWorld.sum_holds, keep_holds, after_holds, capacity_holds) in the bridge world every
 word keeps the same one record, of cost 1, so SUM, KEEP, AFTER and CAPACITY all hold there, and with them
 (prefix_restriction_holds, subword_heredity_holds) C3 and W-her; that world meets the eight declared forms
 and B02's new sentence. (APFPaper1.LoadWorld.spike_no_sum_with_keep) in the spike world no choice of
 kept records and costs gives SUM and KEEP together. (APFPaper1.LoadWorld.warm_no_sum_with_keep_and_after)
 in the warm-up world no choice gives SUM, KEEP and AFTER together.
reading: the four clauses are consistent with the eight declared forms. Each of the two worlds that broke
 C3 and W-her breaks one of the clauses, whatever is taken as the records: the spike world erases, the
 warm-up world keeps alone what it does not keep after another fragment.
not_claimed: that the bridge world's instance is a physical one (nothing is ever drawn in it); that the
 clauses hold of the physical continuation class.
-/
import Theorems.Thm_APFPaper1_Cont_prefix_from_sum_and_keep
import Theorems.Thm_APFPaper1_Cont_load_worlds
import Theorems.Thm_APFB06_bridge_independence_eight

set_option autoImplicit false
open APFPaper1.Continuation

namespace APFB06.BridgeWorld

/-- What a word keeps in the bridge world: the one record, whatever the word. -/
def keptOne : (g : Unit) → WordFrom Frag g → Finset Unit := fun _ _ => {()}

/-- The cost of the one record. -/
def costOne : Unit → NNReal := fun _ => 1

/-- SUM: every bill is the sum of the costs of the records kept. -/
theorem sum_holds (g : Unit) (w : WordFrom Frag g) :
    calibration g (resource g w) = ∑ r ∈ keptOne g w, costOne r := by
  show (1 : NNReal) = ∑ r ∈ ({()} : Finset Unit), costOne r
  rw [Finset.sum_singleton]
  rfl

/-- KEEP: a step erases nothing. -/
theorem keep_holds (g h k : Unit) (w : Word Frag g h) (f : Frag h k) :
    keptOne g ⟨h, w⟩ ⊆ keptOne g ⟨k, w.append (Word.single f)⟩ := Finset.Subset.refl _

/-- AFTER: what a word keeps on its own it keeps after one more fragment. -/
theorem after_holds (g h k : Unit) (f : Frag g h) (w : Word Frag h k) :
    keptOne h ⟨k, w⟩ ⊆ keptOne g ⟨k, Word.cons f w⟩ := Finset.Subset.refl _

/-- CAPACITY: capacity does not shrink along a word. -/
theorem capacity_holds (g a : Unit) (_ : Word Frag g a) : C g ≤ C a := le_refl _

/-- So C3 holds in the bridge world. -/
theorem prefix_restriction_holds (g : Unit) (x : Raw g) (v w : WordFrom Frag g) (hpre : IsPrefix v w)
    (hw : Cont step resource calibration C g x w) : Cont step resource calibration C g x v :=
  cont_prefix_of_sum_and_keep (Rec := fun _ => Unit) step resource calibration C keptOne
    (fun _ => costOne) sum_holds keep_holds g x v w hpre hw

/-- And W-her holds for the whole-word class. -/
theorem subword_heredity_holds :
    SubwordHeredity (Cont step resource calibration C)
      (fun g h M => ∃ x : Raw g, Cont step resource calibration C g x ⟨h, M⟩) :=
  subwordHeredity_of_sum_and_keeps step resource calibration C keptOne costOne sum_holds keep_holds
    after_holds capacity_holds

end APFB06.BridgeWorld

namespace APFPaper1.LoadWorld

/-- The spike world erases: whatever is taken as the records a word keeps and their costs, SUM and KEEP do
not both hold. -/
theorem spike_no_sum_with_keep {Rec : Unit → Type}
    (kept : (g : Unit) → WordFrom Frag g → Finset (Rec g)) (cost : (g : Unit) → Rec g → NNReal)
    (hsum : ∀ (g : Unit) (w : WordFrom Frag g),
      calibration g (resource false g w) = ∑ r ∈ kept g w, cost g r) :
    ¬ ∀ (g h k : Unit) (w : Word Frag g h) (f : Frag h k),
      kept g ⟨h, w⟩ ⊆ kept g ⟨k, w.append (Word.single f)⟩ := fun hkeep =>
  spike_not_prefixMonotone
    (prefixMonotone_of_sum_and_keep (resource false) calibration kept cost hsum hkeep)

/-- The warm-up world keeps alone what it does not keep after another fragment: whatever is taken as the
records and their costs, SUM, KEEP and AFTER do not all hold. -/
theorem warm_no_sum_with_keep_and_after {Rec : Type}
    (kept : (g : Unit) → WordFrom Frag g → Finset Rec) (cost : Rec → NNReal)
    (hsum : ∀ (g : Unit) (w : WordFrom Frag g),
      calibration g (resource true g w) = ∑ r ∈ kept g w, cost r)
    (hkeep : ∀ (g h k : Unit) (w : Word Frag g h) (f : Frag h k),
      kept g ⟨h, w⟩ ⊆ kept g ⟨k, w.append (Word.single f)⟩) :
    ¬ ∀ (g h k : Unit) (f : Frag g h) (w : Word Frag h k),
      kept h ⟨k, w⟩ ⊆ kept g ⟨k, Word.cons f w⟩ := fun hafter =>
  warm_subword_heredity_fails
    (subwordHeredity_of_sum_and_keeps step (resource true) calibration C kept cost hsum hkeep hafter
      (fun _ _ _ => le_refl _))

end APFPaper1.LoadWorld

#print axioms APFB06.BridgeWorld.sum_holds
#print axioms APFB06.BridgeWorld.prefix_restriction_holds
#print axioms APFB06.BridgeWorld.subword_heredity_holds
#print axioms APFPaper1.LoadWorld.spike_no_sum_with_keep
#print axioms APFPaper1.LoadWorld.warm_no_sum_with_keep_and_after
