/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_TheSourceDataOfTheWorldOfMarksInWordForm
title: The source data of the world of marks in word form: the distinctions, the protocols of rows, what a protocol maintains, what a distinction needs, the occupant's alignments and the alignments named
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 14:22 Pacific time: "proceed - check sib note first". A direction.
 No ruling. Target T5 of THE ONE PLAN: the data the proposed form of B06 with the bill said of processes is
 stated on, so that the world in word form can be tried against it.
 CONSULTED FIRST. Def_APFMark_TheWorldOfMarksWithAnythingInside (pass 203), in full: the distinctions, what
 a distinction needs, the alignments; they are carried here with the foundation's class of words in place
 of that world's rule for what can follow. Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes, in
 full.
status: SUPPLIED definitions. What a protocol maintains is what its fragments keep, as the proposed form
 reads it; it is NOT pass 203's "leaves a mark when given nothing". The two can differ where one place
 reads another place's own cell. The clause on use is met by fiat: `uses` is `True`. No declared input is
 consumed.
statement: Delta; Dist; Pr; pOf; maint; suff; uses; Respects; alignOf; actualJoint.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFMark_TheWorldOfMarksWithWordsOfWiresAndReadings
import Definitions.Def_APFB06_ExtensionalJoint
import Definitions.Def_APFB06_PhysicalDomain

set_option autoImplicit false
namespace APFMark.Words

open LawsOfForm APFPaper1.Continuation

/-- The distinction domain: one distinction for each place, its side. As in pass 203. -/
abbrev Delta : (g : Ctx) → (St g → Bool) → Prop := fun g => APFMark.Inside.Delta g

abbrev Dist (g : Ctx) : Type := {d : St g → Bool // Delta g d}

abbrev Pr (g : Ctx) : Type := {p : WordFrom Fr g // p ∈ protocols g}

/-- The protocol of a row: the one-fragment word of its wire. -/
def pOf (g : Ctx) (a : APFMark.Places.Row g.dims.1) : Pr g :=
  ⟨one g (Fr.wire g (APFMark.Inside.prWire g.dims a)), a, rfl⟩

/-- What a protocol maintains: the records its fragments keep. -/
noncomputable def maint (g : Ctx) (p : {p : WordFrom Fr g // p ∈ protocols g}) :
    Set (Fin (g.dims.1 + 1)) :=
  ↑(keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) keptFrag g p.val.2)

/-- A distinction needs the record of its own place. -/
def suff (g : Ctx) (_ : {p : WordFrom Fr g // p ∈ protocols g}) (s : Set (Fin (g.dims.1 + 1)))
    (d : {d : St g → Bool // Delta g d}) : Prop := APFMark.Inside.placeOf g d ∈ s

def uses (g : Ctx) (_ : {p : WordFrom Fr g // p ∈ protocols g})
    (_ : {d : St g → Bool // Delta g d}) (_ : Set (Fin (g.dims.1 + 1))) : Prop := True

/-- That each distinction of each context is fixed by what can follow. -/
abbrev Respects : Prop :=
  ∀ (g : Ctx) (d : {d : St g → Bool // Delta g d}) (x y : St g),
    InClass g x = InClass g y → d.val x = d.val y

/-- The occupant's alignment at an interface: it sits at a state where exactly the places of `H` read
marked, and carries their distinctions. As in pass 203. -/
noncomputable def alignOf (hr : Respects) (g : Ctx) (H : Finset (Fin (g.dims.1 + 1))) :
    APFB06.OriginalAlignment (InClass g) (APFB06.physicalDomain (InClass g) (Delta g) (hr g)) where
  carrier := APFB01.physicalClass (InClass g) (APFMark.Inside.stateOf g H)
  carried := (APFMark.Inside.heldOf g H).map
    (APFB06.taskEquiv (InClass g) (Delta g) (hr g)).symm.toEmbedding
  active := by
    intro t ht
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    have h := Classical.choose_spec (g.free (fun i => decide (i ∈ H))) i
    exact h.trans (decide_eq_true hi)

/-- The alignments: one for each context and each set of its places. -/
def actualJoint (hr : Respects) : Set (Sigma fun g : Ctx =>
    APFB06.OriginalAlignment (InClass g) (APFB06.physicalDomain (InClass g) (Delta g) (hr g))) :=
  {o | ∃ (g : Ctx) (H : Finset (Fin (g.dims.1 + 1))), o = ⟨g, alignOf hr g H⟩}

end APFMark.Words
