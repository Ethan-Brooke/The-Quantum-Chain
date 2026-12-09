/-
APF Foundation Ledger — definition node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-16; not
 gated, not reviewed, not released, not bundled, not built in the ledger repo, not built on the build
 machine)
name: APFPaper1_KeptByFragments
title: What a word keeps when records are kept fragment by fragment: the records its fragments keep, and nothing else
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
ruling: the author, 2026-11-16 19:45 HST, "Yes", to "Is 'a word keeps what its fragments keep, and nothing
 else' what you mean by a record being kept?"
 (RULING_a_word_keeps_what_its_fragments_keep_and_nothing_else_2026-11-16). Before it, 19:34 HST: "Those
 facts are all derivable", of the three supplied facts under the group of holds.
source: the builder seat's Def_APFPaper1_ContinuationWords (Word, WordFrom, nullWord). This seat's
 Thm_APFPaper1_Cont_prefix_from_sum_and_keep and Thm_APFPaper1_Cont_identity_from_sum (the record
 sentences SUM, KEEP, AFTER and EMPTY, each said there of a SUPPLIED rule for what a word keeps);
 Thm_APFB06_moving_world and Thm_APFB06_shared_world, whose own rule is this one ("what a word keeps: the
 records its fragments keep"). Paper 1 Supplement v9.28:2889-2891 (the empty family is realized by the
 empty protocol at zero cost).
standing: A DEFINITION, by the author's ruling of 19:45 HST. This file was first typed at 19:39 HST as this
 seat's own, not ruled; that copy is kept as Old/Def_APFPaper1_KeptByFragments_pre-reheading_2026-11-16.lean.
 The code is unchanged. The definition says more than the record sentences KEEP and AFTER: those say a
 word keeps at least what its parts keep, and this says it keeps nothing else. What each fragment keeps
 (keptFrag) stays SUPPLIED. Not an input: FOUNDATION_INPUTS is unchanged.
definitions:
 - keptByFragments: given what each fragment keeps, a word keeps the union of what its fragments keep. The
   empty word has no fragment and keeps nothing.
 - keepsFW: the same as a rule on words from a context, in the form Def_APFPaper5_K2_HoldWord takes.
not claimed: that records are kept fragment by fragment in the physical continuation class. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
no structure, no class, no Prop-valued field.
-/
import Definitions.Def_APFPaper1_ContinuationWords
import Mathlib.Data.Finset.Union

set_option autoImplicit false
namespace APFPaper1.Continuation

universe uC uF uK
variable {Context : Type uC} {Frag : Context → Context → Type uF}

/-- What a word keeps when each fragment keeps its own records: the union, over the fragments of the word,
of what they keep. `keptFrag g h k f` is what the fragment `f` from `h` to `k` keeps, as records of the
context `g` whose ledger is being read. -/
def keptByFragments {Rec : Context → Type uK} [∀ g, DecidableEq (Rec g)]
    (keptFrag : (g h k : Context) → Frag h k → Finset (Rec g)) (g : Context) :
    {h k : Context} → Word Frag h k → Finset (Rec g)
  | _, _, Word.nil _ => ∅
  | _, _, Word.cons (g := h) (h := m) f w => keptFrag g h m f ∪ keptByFragments keptFrag g w

/-- The same, as a rule on the words from a context. -/
def keepsFW {Rec : Context → Type uK} [∀ g, DecidableEq (Rec g)]
    (keptFrag : (g h k : Context) → Frag h k → Finset (Rec g)) :
    (g : Context) → WordFrom Frag g → Rec g → Prop :=
  fun g w r => r ∈ keptByFragments keptFrag g w.2

end APFPaper1.Continuation
