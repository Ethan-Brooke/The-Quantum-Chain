/-
APF Foundation Ledger — definition node DRAFT, PROPOSED FORM ONLY (session EthanBrooke-01WrrBvu, 2026-11-20;
 not gated, not reviewed, not released, not a live node)
name: APF_B06_DeclaredInput_r2_proposed_on_words
title: A proposed declared form for all eleven sentences of the reduced B06 of proposed inputs revision 2026-11-18.1: the form for sentences 1 to 9 read on the foundation's words, with the two kept sentences on processes added
inputs_revision: 2026-11-18.3
proposed_for_inputs_revision: 2026-11-18.1, the pull-back seat's proposal (NOT INSTALLED; it has no
 permission line; it was drafted against revision 2026-11-17.4 and the live file is 2026-11-18.3)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. FOUNDATION_INPUTS revision 2026-11-18.3, read on the build machine on
 2026-11-20 (sha256 95815d3a9ef01dd631bd52729a66a79531ff4590ed44d451be5882af20cc35b2): of B06,
 amendment_20261117 in full ("A process that keeps no record costs nothing.") and of
 amendment_20261117b the added sentences, placement, terms, scope, formal reference and the open
 list ("A process that keeps no record changes nothing that is recorded."). The proposed revision
 2026-11-18.1 keeps both sentences as its tenth and eleventh; its own text for them was read in pass
 95 and not again. The pull-back seat's Def_APFB06_FreeOnWords (header and code),
 Def_APFPaper5_K2_RecordedSideStill (code and the first lines of its header) and
 Def_APFPaper1_KeptByFragments (code), in this tree with their bytes unchanged. This seat's
 Def_APFPaper1_ContinuationWords (code), Thm_APFB06_amendedB06_whole_word_reading (in full),
 Def_APF_B01_DeclaredInput (PhysicalState, physicalClass) and Def_APF_B06_DeclaredInput_r2_proposed
 (pass 95).
status: PROPOSED, NOT A DECLARED FORM. Nothing rests on it. Its fidelity is not certified.
statement: AmendedB06_20261118_proposed_on_words takes the foundation's word data (fragments, the step
 relation, the resource of every word, the calibration, the capacities) with what each fragment keeps
 added as data, and says three things. First, the form of pass 95 for sentences 1 to 9, with a
 process of a context a word of that context, a protocol a word, the whole resource of a protocol the
 resource of that word, and what a protocol keeps the records its fragments keep. Second (sentence
 10), every word of every context that keeps no record has calibrated bill zero: the pull-back seat's
 FreeOnWords. Third (sentence 11), no word that begins and ends in a context and keeps no record
 changes how any distinction of that context's domain reads: if it runs from one raw state to
 another, each distinction of the domain reads on the second as on the first.
choices made here, each open to the author, beside the four of pass 95: (e) what a protocol keeps is
 not a datum of this form; it is what the fragments of the protocol keep. The pull-back seat's header
 of Def_APFB06_FreeOnWords records the author's word of 2026-11-17 09:14 HST for that reading; this
 seat did not read the ruling record itself. (f) "every distinction of the context" in sentence 11 is
 said of B06's own domain, read on physical objects, so no second list of distinctions is supplied.
 (g) sentence 11 is said of words that begin and end in the same context, as its scope in the inputs
 file says. (h) a protocol is a word of its context: this seat's whole-word reading of B06.
not in this form: that the bill of a word is the sum of the costs of the records it keeps; anything
 about a word that keeps a record; sentence 7 said of processes.
-/
import Definitions.Def_APF_B06_DeclaredInput_r2_proposed
import Definitions.Def_APFB06_FreeOnWords

set_option autoImplicit false
namespace APFB06
open APFPaper1.Continuation

/-- The proposed form of the reduced B06, all eleven sentences, on the foundation's words. -/
def AmendedB06_20261118_proposed_on_words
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
  AmendedB06_20261118_proposed (Cont step resource calibration C) D protocols J
      (fun g p => resource g p.val) calibration C actualJoint
      (fun g p => (↑(keptByFragments keptFrag g p.val.2) : Set (Record g)))
      sufficient usesToRealize tested epsilon ∧
    FreeOnWords resource calibration keptFrag ∧
    ∀ (g : Context) (W : Word Frag g g) (x y : Raw g),
      keptByFragments keptFrag g W = ∅ → Executes step W x y →
        ∀ f ∈ D g, f (APFB01.physicalClass (Cont step resource calibration C g) y) =
          f (APFB01.physicalClass (Cont step resource calibration C g) x)

end APFB06
