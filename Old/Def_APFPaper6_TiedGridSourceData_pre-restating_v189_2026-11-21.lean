/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_TiedGridSourceData
title: Source data for the world with the tie: the distinctions of a context (a side of a way's present mark at a place, or a side of the mark of the pair at a place), the record each needs, the protocols, and an occupant that is a tied pair, so that the world can be put to B06's forms
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. This seat's Def_APFPaper6_TheTieAsAWord (pass 94), read down to gainRec: the
 world these data are laid on. This seat's Def_APFPaper6_TwoWaysSourceData (pass 98), which this file
 follows. Def_APFPaper6_TwoWaysOnTheGrid (recAt, the record type) and Def_APFPaper6_TheMarkOfThePair
 (tiedAt). Def_APFB06_PhysicalDomain and Def_APF_B06_DeclaredInput.
status: SUPPLIED DATA for a consistency world. Nothing here is derived, and nothing is from the eight
 declared inputs. The world's making of the mark of the pair is itself supplied and NOT RULED (pass
 93). Choices of this seat's, none ruled: the distinctions of a context are the records of the two
 ways' present marks at every place and the pair's records at every place for those marks; a protocol
 is a word that keeps such records only; a set of records is sufficient for a distinction when it
 holds the distinction's record; the occupant is a pair tied at a place, where the pair's record of
 the side "opposed" reads true and nothing else is recorded, and it carries that one distinction.
statement: the definitions recOfDn, rdFr, Delta, Dist, dd, keyOf, recOfD, protocols, Pr, pNone, pRead,
 keptP, maint, suff, uses, wholeRes, occ, heldD, Respects, alignA, actualJoint, pKeep; and one
 instance. The record of a distinction is found by choice from the distinction as a function; that it
 is the right record is proved in the theorem file.
not claimed: that the world is the physical one; that there is a making of the mark of the pair. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived.
-/
import Definitions.Def_APFPaper6_TheTieAsAWord
import Definitions.Def_APF_B06_DeclaredInput
import Definitions.Def_APFB06_ExtensionalJoint
import Definitions.Def_APFB06_PhysicalDomain

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.TiedGrid

/-- The record of what is read. -/
def recOfDn (c : Ctx) : Dn → Rc
  | Sum.inl d => wayRec d.1 c d.2.1 d.2.2
  | Sum.inr d => pairRec c d.1 d.2

/-- The reading fragment of what is read. -/
def rdFr (c : Ctx) : (d : Dn) → Fr c c
  | Sum.inl d => Fr.rd c d.1 d.2.1 d.2.2
  | Sum.inr d => Fr.rdPair c d.1 d.2

/-- The distinction domain of each context: the readings. -/
abbrev Delta : (c : Ctx) → (St → Bool) → Prop := fun c f => ∃ d : Dn, f = readSide c d

noncomputable instance instDecEqDomain (c : Ctx) : DecidableEq {f : St → Bool // Delta c f} :=
  Classical.decEq _

abbrev Dist (c : Ctx) : Type := {f : St → Bool // Delta c f}

/-- The distinction of what is read. -/
def dd (c : Ctx) (d : Dn) : Dist c := ⟨readSide c d, ⟨d, rfl⟩⟩

/-- What a distinction reads, found from the distinction as a function. -/
noncomputable def keyOf (c : Ctx) (D : Dist c) : Dn := Classical.choose D.property

/-- The record a distinction needs: its own. -/
noncomputable def recOfD (c : Ctx) (D : Dist c) : Rc := recOfDn c (keyOf c D)

/-- Protocols: the words of a context that keep records of its present marks only, a way's or the
pair's, at any place. -/
def protocols : (c : Ctx) → Set (WordFrom Fr c) := fun c =>
  {w | ∀ r ∈ keptByFragments (Rec := fun _ => Rc) keptFrag c w.2, ∃ d : Dn, r = recOfDn c d}

abbrev Pr (c : Ctx) : Type := {p : WordFrom Fr c // p ∈ protocols c}

/-- The protocol that does nothing. -/
def pNone (c : Ctx) : Pr c :=
  ⟨⟨c, Word.nil c⟩, by
    intro r hr
    exact absurd hr (Finset.notMem_empty r)⟩

/-- The protocol that reads one record. -/
def pRead (c : Ctx) (d : Dn) : Pr c :=
  ⟨⟨c, Word.cons (rdFr c d) (Word.nil c)⟩, by
    intro r hr
    have hr' : r ∈ kf (rdFr c d) ∪ (∅ : Finset Rc) := hr
    rw [Finset.union_empty] at hr'
    cases d with
    | inl d => exact ⟨Sum.inl d, Finset.mem_singleton.mp hr'⟩
    | inr d => exact ⟨Sum.inr d, Finset.mem_singleton.mp hr'⟩⟩

/-- What a protocol keeps: the records its fragments keep. -/
def keptP (c : Ctx) (p : Pr c) : Finset Rc :=
  keptByFragments (Rec := fun _ => Rc) keptFrag c p.val.2

def maint (c : Ctx) (p : {p : WordFrom Fr c // p ∈ protocols c}) : Set Rc :=
  ↑(keptByFragments (Rec := fun _ => Rc) keptFrag c p.val.2)

def suff (c : Ctx) (_ : {p : WordFrom Fr c // p ∈ protocols c}) (s : Set Rc)
    (D : {f : St → Bool // Delta c f}) : Prop := recOfD c D ∈ s

def uses (c : Ctx) (_ : {p : WordFrom Fr c // p ∈ protocols c})
    (_ : {f : St → Bool // Delta c f}) (_ : Set Rc) : Prop := True

def wholeRes (c : Ctx) (p : {p : WordFrom Fr c // p ∈ protocols c}) : Res c :=
  resource c p.val

/-- Where the occupant is placed: a pair tied at `p0`. The pair's record of the side "opposed" at
`p0` reads true, nothing else is recorded, and the joint is the tied one there. -/
def occ (p0 : V3) : St :=
  (fun r => decide (r = pairRec (0, 0) p0 false), TwoWaysGrid.tiedAt p0)

noncomputable def heldD (p0 : V3) : Finset (Dist (0, 0)) := {dd (0, 0) (Sum.inr (p0, false))}

/-- That each distinction of each context is fixed by what can follow. -/
abbrev Respects (C : NNReal) : Prop :=
  ∀ (c : Ctx) (D : {f : St → Bool // Delta c f}) (x y : St),
    InClass C c x = InClass C c y → D.val x = D.val y

/-- The occupant's alignment, in the first context: a pair tied at `p0`, carrying the distinction of
the pair's record there. -/
noncomputable def alignA (C : NNReal) (hr : Respects C) (p0 : V3) :
    APFB06.OriginalAlignment (InClass C (0, 0))
      (APFB06.physicalDomain (InClass C (0, 0)) (Delta (0, 0)) (hr (0, 0))) where
  carrier := APFB01.physicalClass (InClass C (0, 0)) (occ p0)
  carried := (heldD p0).map
    (APFB06.taskEquiv (InClass C (0, 0)) (Delta (0, 0)) (hr (0, 0))).symm.toEmbedding
  active := by
    intro t ht
    obtain ⟨D, hD, rfl⟩ := Finset.mem_map.mp ht
    rw [Finset.mem_singleton.mp hD]
    show decide (pairRec (0, 0) p0 false = pairRec (0, 0) p0 false) = true
    exact decide_eq_true rfl

def actualJoint (C : NNReal) (hr : Respects C) (p0 : V3) : Set (Sigma fun c =>
    APFB06.OriginalAlignment (InClass C c)
      (APFB06.physicalDomain (InClass C c) (Delta c) (hr c))) :=
  {⟨(0, 0), alignA C hr p0⟩}

/-- The occupant's protocol: the reading of the pair's record at `p0`. -/
def pKeep (p0 : V3) : Pr (0, 0) := pRead (0, 0) (Sum.inr (p0, false))

end APFPaper6.TiedGrid
