/-
APF Foundation Ledger — input node DRAFT, INTAKE CANDIDATE (builder seat, session EthanBrooke-01WrrBvu,
 2026-11-21; not gated, not cold-reviewed, not released, not a live node)
name: APF_B02_DeclaredInput_r2
title: Declared input — B02 — Physical distinction
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF Reconstruction Spine/FOUNDATION_INPUTS.json; revision 2026-11-20.2; SHA-256
 05c831bf6e786f168d9a9f0bb366b496388bd049960e9df3ca0acad8680d6252; declared input B02, current_wording. The
 second sentence entered at revision 2026-11-14.1 (amendment_20261114) on the author's words of 2026-11-14
 03:04, 03:11 and 06:10 HST (RULING_cube_into_B02_2026-11-14, sha256
 3f22590da8383bb4580a4c69035ee747e07b12cbda686a7418711c911bc1ff30) and is unchanged since. It is the
 author's sentence and is not taken from a Supplement. The first sentence is B02's original wording; its
 source vocabulary is that of the live node (Supplement v9.27:1744-1757,2615-2617).
statement: A distinction is a finite, enforceable separator of continuation profiles. Every combination of
 sides of every finite family of distinctions is held by some potential state.
encoding: APFB02.AmendedB02_20261114 has two conjuncts. The first is the body of the live declared form
 APFB02.B02SourceMeaning (node 2d6854de-b2dd-4db3-8be5-57bbbb64efb6), copied without change.
 Thm_APFB02_the_amended_B02_gives_B02_as_it_stood_and_what_its_second_sentence_says obtains the live form
 by taking the first conjunct, which Lean accepts only if the copy and the live body are the same
 statement. The second conjunct: in every context, for every finite list of the distinctions of the domain
 and every assignment of a side to each distinction, some raw state holds each listed distinction on its
 assigned side. The assignment is made to distinctions and not to places in the list, so a distinction
 listed twice asks nothing more: each distinction is counted once, as the inputs file's scope for the
 sentence says. A list is used so that this node imports Init only, as the live declared form of B02 does;
 the same theorem file gives the sentence for finite sets.
terms: the inputs file gives, for the second sentence: "A side of a distinction is one of the two parts into
 which it separates the potential states of its context. A combination of sides assigns one side to each
 member of a family. Held: some potential state lies on every assigned side." A potential state is typed
 as a raw state of the context. The inputs file's scope for the sentence ends: "No claim that such a state
 is actual, admissible, occupied or reachable."
fidelity exposure: the second conjunct is said of the domain as the distinctions themselves, each once; a
 domain that held a distinction together with a reading made from distinctions (the same one read the
 other way, or two read together) would break it, and with the empty family it says that every context
 has a potential state. The theorem file proves each of these three.
standing: an INTAKE CANDIDATE for the spine path, prepared on the author's words of 2026-11-21 18:12 HST,
 "way 2 - lets finish b02" (RULING_way_2_for_the_repository_and_finish_B02_2026-11-21). The inputs file
 gives the form of this sentence formal_fidelity_status "PROPOSED_NOT_CERTIFIED" and names as proposed
 APFB02.B02SourceMeaning_r2, the live form together with APFB02.EveryCombinationHeld on the domain; the
 theorem file proves this node's form equivalent to the live form together with the sentence for finite
 sets, written out. This file changes no line of the inputs. The definition is that of this seat's draft
 Def_APF_B02_DeclaredInput_r2_whole_proposed of 2026-11-14, under the name it would carry as a node.
not_claimed: that the form is certified, cold-reviewed or gated; that the live node 2d6854de is deprecated,
 which is the author's and the auditor's to say; that any given distinction is in a context's domain; that
 a state that holds a combination is actual, reachable or occupied; that the distinctions of a context
 tell its states apart. The reading of B02's first sentence recorded in the inputs file
 (reading_20261114_list_complete) is a reading and adds no sentence; it is not part of this form.
corrected: 2026-11-22, on the author's word of 09:45 HST, "correct the false clause in the header file".
 The encoding field said that this node imports Init only "as every declared-input node does". That was
 not so: in the repository the declared forms of B04, B06, B07a and B07b import Mathlib, those of B03 and
 B05 import the shared family-cost module, and B06's imports B01's as well. The field now says "as the
 live declared form of B02 does", which imports Init and nothing else. The pull-back seat's audit agent
 found the clause. No line after this opening comment was changed.
-/
import Init

/-! B02 declared-input predicate at inputs revision 2026-11-20.2, both sentences.
The parameters carry the mandatory source vocabulary of the live B02 module
(Def_APF_B02_DeclaredInput, revision 2026-10-04.1), which reads, word for word:
"For EVERY original source context: X is its entire raw substrate, Q its full
finite process universe, P its ORIGINAL finite admissible enforcement protocols,
and Delta its entire physical distinction domain (not all arbitrary predicates,
not an occupied or tested subfamily). The complete resolution/perturbation/
lifetime/confidence contract remains part of this fixed source context.
maintained, sufficient and usesToRealize denote the SAME original physical
records and actual use relation from Supplement v9.27:1744-1757,2615-2617.
This factors the historical B02SourceMeaning by removing resource/calibration
fields which its body never reads. No calibration law is renamed or asserted.
The physical interpretation is mandatory source vocabulary, not a theorem
certifying arbitrary instances of these parameters. B01 is not redefined."
Nothing about the parameters is restated or changed here.
-/
set_option autoImplicit false
universe uG uX uQ uP uR
namespace APFB02

/-- B02 as amended on 2026-11-14: both sentences of its current wording, in one definition. -/
def AmendedB02_20261114
    {Context : Type uG} {X : Context → Type uX} {Q : Context → Type uQ}
    {P : Context → Type uP} {Record : Context → Type uR}
    (Cont : (g : Context) → X g → Q g → Prop)
    (Delta : (g : Context) → (X g → Bool) → Prop)
    (maintained : (g : Context) → P g → Record g → Prop)
    (sufficient : (g : Context) → P g → (Record g → Prop) →
      {d : X g → Bool // Delta g d} → Prop)
    (usesToRealize : (g : Context) → P g →
      {d : X g → Bool // Delta g d} → (Record g → Prop) → Prop) : Prop :=
  (∀ g (d : {f : X g → Bool // Delta g f}),
    (∀ x y, Cont g x = Cont g y → d.val x = d.val y) ∧
    (∃ x y, d.val x ≠ d.val y) ∧
    ∃ (p : P g) (sigma : Record g → Prop),
      (∀ r, sigma r → maintained g p r) ∧
      sufficient g p sigma d ∧ usesToRealize g p d sigma) ∧
  ∀ (g : Context) (l : List {f : X g → Bool // Delta g f})
    (v : {f : X g → Bool // Delta g f} → Bool),
    ∃ x : X g, ∀ e ∈ l, e.val x = v e

end APFB02
