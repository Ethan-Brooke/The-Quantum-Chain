/-
APF Foundation Ledger — definition node DRAFT, PROPOSED FORM ONLY (session EthanBrooke-01WrrBvu, 2026-11-20;
 not gated, not reviewed, not released, not a live node)
name: APF_B06_DeclaredInput_r2_proposed_bill_on_processes
title: A proposed declared form for the reduced B06 with its seventh sentence said of every process, as the author ruled on 2026-11-20: every process pays epsilon for each record it keeps, and nothing else
inputs_revision: 2026-11-18.3
proposed_for_inputs_revision: none yet. The wording typed here is that of the pull-back seat's proposed
 revision 2026-11-18.1 (NOT INSTALLED; no permission line) with one word changed in its seventh
 sentence by the author's ruling below. No proposed inputs file carries the changed wording.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author's word of 2026-11-20 09:29 HST, "Say process, keep going on this
 work", to this seat's question whether sentence 7 should say "process" instead of "protocol" (this
 seat's record RULING_sentence_7_of_the_reduced_B06_says_process_2026-11-20). The pull-back seat's
 PROPOSED_FOUNDATION_INPUTS_rev_2026-11-18.1.json, on the build machine: of B06's amendment of
 2026-11-18 the terms, scope, open list, what is not asserted and the recorded consequence, each in
 full. Its open list: "Whether the third sentence should say "process" where it says "protocol": his
 ruling of 2026-11-18 05:48 HST was put and given of protocols; said of processes it would give "A
 process that keeps no record costs nothing." as well, and that sentence could then go." The pull-back
 seat's RULING_SUM_option_B_the_narrow_sentence_goes_into_the_inputs_2026-11-17 (first 5000 characters)
 and TEE_UP_the_standing_of_SUM_2026-11-17 (first 5000 characters of about 10000), on the build
 machine. This seat's Def_APF_B06_DeclaredInput_r2_proposed (pass 95) and
 Def_APF_B06_DeclaredInput_r2_proposed_on_words (pass 96).
status: PROPOSED, NOT A DECLARED FORM. Nothing rests on it. Its fidelity is not certified.
statement: AmendedB06_proposed_bill_on_processes is the form of pass 96 with two changes. Sentence 7
 is said of every word of every context: epsilon is positive, and the calibrated bill of a word is
 epsilon times the number of records its fragments keep. And sentence 10 is no longer a part of the
 form: it follows (Thm_APFB06_the_proposed_form_with_the_bill_said_of_processes_and_what_it_gives).
 Sentences 1 to 6, 8, 9 and 11 are as in pass 96.
WHAT THIS CHANGES, said plainly: with "process" the sentence is the reading the records call SUM, at
 one cost epsilon for every record of a context. By the pull-back seat's record of 2026-11-17 04:25
 HST the author then chose to put only the narrow sentence into the inputs and to leave SUM an adopted
 reading. The ruling of 2026-11-20 is later and is the author's; this seat types it and flags it.
choices made here, each open to the author, beside (a) to (h) of passes 95 and 96: (i) a record kept
 by two fragments of one word is paid for once: "each record it keeps" is counted over the set of
 records the word keeps. (j) a word that leaves its context pays at the epsilon of the context it
 starts in, for the records read in that context's ledger. (k) whether sentence 10 stays in the
 wording is not ruled; this form gives it either way.
-/
import Definitions.Def_APF_B06_DeclaredInput_r2_proposed_on_words

set_option autoImplicit false
namespace APFB06
open APFPaper1.Continuation

/-- The proposed form of the reduced B06 with the bill said of every process. The first conjunct is
sentences 1 to 4 and 9; the second is sentences 5 to 8, in every context, with sentence 7 said of
every word; the third is sentence 11. -/
def AmendedB06_proposed_bill_on_processes
    {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
    [∀ g, DecidableEq (Record g)]
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g)
    (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
    (D : (g : Context) → Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
    (protocols : (g : Context) → Set (WordFrom Frag g))
    (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) →
      Set {p // p ∈ protocols g})
    (actualJoint :
      Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
      Task (Cont step resource calibration C g) (D g) → Prop)
    (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
      Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)
    (tested : (g : Context) → Task (Cont step resource calibration C g) (D g) → Prop)
    (epsilon : Context → ℝ) : Prop :=
  (∃ o : Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g),
    o ∈ actualJoint ∧ o.2.carried.Nonempty ∧
    originalCost (J o.1) (fun p : {p // p ∈ protocols o.1} => resource o.1 p.val)
      (calibration o.1) o.2.carried ≤ (C o.1 : ENNReal) ∧
    ∃ p : {p // p ∈ protocols o.1}, p ∈ J o.1 o.2.carried ∧
      (∃ x : Raw o.1, Cont step resource calibration C o.1 x p.val) ∧
      APFPaper1.Source.DrawsExactly
        (fun q : {p // p ∈ protocols o.1} =>
          (↑(keptByFragments keptFrag o.1 q.val.2) : Set (Record o.1)))
        (sufficient o.1) (usesToRealize o.1) (tested o.1) p o.2.carried ∧
      APFPaper1.Source.EveryPartDrawnAlone
        (fun q : {p // p ∈ protocols o.1} =>
          (↑(keptByFragments keptFrag o.1 q.val.2) : Set (Record o.1)))
        (sufficient o.1) (usesToRealize o.1) (tested o.1) o.2.carried) ∧
  (∀ g : Context,
    APFPaper1.Source.OneRecordEach
      (fun q : {p // p ∈ protocols g} => (↑(keptByFragments keptFrag g q.val.2) : Set (Record g)))
      (sufficient g) (usesToRealize g) ∧
    APFPaper1.Source.EveryRecordIsDrawn
      (fun q : {p // p ∈ protocols g} => (↑(keptByFragments keptFrag g q.val.2) : Set (Record g)))
      (sufficient g) (usesToRealize g) (tested g) ∧
    0 < epsilon g ∧
    (∀ w : WordFrom Frag g,
      (calibration g (resource g w) : ℝ) =
        epsilon g * ((keptByFragments keptFrag g w.2).card : ℝ)) ∧
    ∃ q0 : {p // p ∈ protocols g},
      APFPaper1.Source.DrawsExactly
        (fun q : {p // p ∈ protocols g} =>
          (↑(keptByFragments keptFrag g q.val.2) : Set (Record g)))
        (sufficient g) (usesToRealize g) (tested g) q0 ∅) ∧
  ∀ (g : Context) (W : Word Frag g g) (x y : Raw g),
    keptByFragments keptFrag g W = ∅ → Executes step W x y →
      ∀ f ∈ D g, f (APFB01.physicalClass (Cont step resource calibration C g) y) =
        f (APFB01.physicalClass (Cont step resource calibration C g) x)

end APFB06
