/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-14; not
 gated, not reviewed, not released, not built in the ledger repo)
name: APFPaper1_Cont_subword_gives_prefix
title: For the whole-word continuation class, contiguous-subword heredity gives prefix restriction
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28:1231 (C3, prefix restriction), 3301 (W-her, contiguous-subword heredity:
 "The continuation axioms deliver this only for execution-initial segments"). Def_APFPaper1_ContinuationWords
 and Def_APFPaper1_ContextualEquivalence (seat 01WrrBvu): Cont, IsPrefix, sandwich, SubwordHeredity.
 Codebank: no statement of prefix restriction or of subword heredity for continuation words was found
 (apf/continuation_calculus.py uses "hereditary" for set systems, a different notion).
consumes_inputs: none. Ordinary mathematics on the definitions.
statement: take the whole-word class Cont as the definedness predicate, and call a word admissible when it
 is in Cont from some raw possibility. If every contiguous subword of a defined word is admissible (W-her),
 then every initial segment of a member of Cont g x is a member of Cont g x (C3).
reading: with the whole-word budget, W-her is at least as strong as C3. The budget does not depend on the
 raw possibility, and an initial segment of an executing word executes from the same possibility.
not_claimed: the converse, which fails (Thm_APFPaper1_Cont_load_worlds); that either clause holds.
-/
import Definitions.Def_APFPaper1_ContextualEquivalence

set_option autoImplicit false
namespace APFPaper1.Continuation

universe uC uF uX uR
variable {Context : Type uC} {Frag : Context → Context → Type uF} {Raw : Context → Type uX}
  {R : Context → Type uR}

theorem prefix_closed_of_subwordHeredity
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g)
    (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
    (hher : SubwordHeredity (Cont step resource calibration C)
      (fun g h M => ∃ x : Raw g, Cont step resource calibration C g x ⟨h, M⟩))
    (g : Context) (x : Raw g) (v w : WordFrom Frag g) (hpre : IsPrefix v w)
    (hw : Cont step resource calibration C g x w) :
    Cont step resource calibration C g x v := by
  obtain ⟨u, hu⟩ := hpre
  have hw' : Cont step resource calibration C g x (sandwich (Word.nil g) v.2 u) := by
    show Cont step resource calibration C g x ⟨w.1, v.2.append u⟩
    rw [← hu]
    exact hw
  obtain ⟨_, _, hb⟩ := hher g g v.1 w.1 (Word.nil g) v.2 u x hw'
  exact ⟨isPrefix_executes step v w ⟨u, hu⟩ x hw.1, hb⟩

end APFPaper1.Continuation

#print axioms APFPaper1.Continuation.prefix_closed_of_subwordHeredity
