/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFOne_TheSourceDataOfTheOneWorld
title: The source data of the one world: a protocol is a grid protocol followed by a marks protocol; what a protocol keeps; a record reads a distinction when it is that grid reading's record or that place's; the occupant, a tied pair and the modulator's marked place, carrying the pair's record and the place's side
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's words of 2026-11-26, 19:11 and 19:24 Pacific time: "Excellent - proceed. Let’s take
 time along the way to identify more cross ties between the worlds that we can use to make it more robust";
 "Ok proceed then". Directions. No ruling. The two worlds' own source data:
 Def_APFPaper6_TiedGridSourceData and Def_APFMark_TheSourceDataOfTheWorldOfMarksInWordForm.
status: SUPPLIED definitions. Choices: (1) the protocols of a joined context are the words that run a
 protocol of the grid and then a protocol of the marks; (2) a set of records is sufficient for a distinction
 when it holds a record that reads it; (3) the clause on use is met by fiat (uses is True), as in both
 worlds; (4) the occupant sits at the grid's first context and the marks' modulator, as a pair tied at a
 place and the modulator's place marked, and carries two distinctions, one of each half. No declared input
 is consumed.
statement: pairWord; protocols; Pr; maint; Reads; suff; uses; Respects; occ; dGrid; dMarks; heldOne;
 alignOne; actualJoint; pKeepOne; pPart; zeroField; pNoneOne.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFOne_TheDistinctionsOfTheOneWorld
import Definitions.Def_APFPaper6_TiedGridSourceData
import Definitions.Def_APFMark_TheSourceDataOfTheWorldOfMarksInWordForm

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFOne

/-- A word that runs a grid word and then a marks word. -/
def pairWord {a : GCtx} {b : MCtx} (p : WordFrom APFPaper6.TiedGrid.Fr a)
    (q : WordFrom APFMark.Words.Fr b) : WordFrom Fr (a, b) :=
  ⟨(p.1, q.1), (liftGrid b p.2).append (liftMarks p.1 q.2)⟩

/-- The protocols of a joined context: a protocol of the grid followed by a protocol of the marks. -/
def protocols : (g : Ctx) → Set (WordFrom Fr g) := fun g =>
  {w | ∃ p ∈ APFPaper6.TiedGrid.protocols g.1, ∃ q ∈ APFMark.Words.protocols g.2, w = pairWord p q}

abbrev Pr (g : Ctx) : Type := {p : WordFrom Fr g // p ∈ protocols g}

/-- What a protocol maintains: the records its fragments keep. -/
noncomputable def maint (g : Ctx) (p : {p : WordFrom Fr g // p ∈ protocols g}) : Set (Rec g) :=
  ↑(keptByFragments (Rec := Rec) keptFrag g p.val.2)

/-- A record reads a distinction: the record of that grid reading, or the record of that place. -/
def Reads (g : Ctx) (r : Rec g) (D : St g → Bool) : Prop :=
  (∃ d : APFPaper6.TiedGrid.Dn, D = gridSide g d ∧ r = Sum.inl (APFPaper6.TiedGrid.recOfDn g.1 d)) ∨
    (∃ i : Fin (g.2.dims.1 + 1), D = marksSide g i ∧ r = Sum.inr i)

/-- A set of records is sufficient for a distinction when it holds a record that reads it. -/
def suff (g : Ctx) (_ : {p : WordFrom Fr g // p ∈ protocols g}) (s : Set (Rec g))
    (D : {f : St g → Bool // Delta g f}) : Prop := ∃ r ∈ s, Reads g r D.val

def uses (g : Ctx) (_ : {p : WordFrom Fr g // p ∈ protocols g})
    (_ : {f : St g → Bool // Delta g f}) (_ : Set (Rec g)) : Prop := True

/-- That each distinction of each context is fixed by what can follow. -/
abbrev Respects (C : NNReal) : Prop :=
  ∀ (g : Ctx) (D : {f : St g → Bool // Delta g f}) (x y : St g),
    InClass C g x = InClass C g y → D.val x = D.val y

/-- The occupant's context: the grid's first context and the marks' modulator. -/
abbrev gOne : Ctx := ((0, 0), APFMark.Inside.modulator)

/-- Where the occupant sits: a pair tied at `p0`, and the modulator's place marked. -/
noncomputable def occ (p0 : V3) : St gOne :=
  (APFPaper6.TiedGrid.occ p0, APFMark.Inside.stateOf APFMark.Inside.modulator Finset.univ)

/-- The grid distinction the occupant carries: the pair's record of the side opposed at `p0`. -/
def dGrid (p0 : V3) : Dist gOne := ⟨gridSide gOne (Sum.inr (p0, false)), Or.inl ⟨_, rfl⟩⟩

/-- The marks distinction the occupant carries: the side of the modulator's place. -/
def dMarks : Dist gOne := ⟨marksSide gOne 0, Or.inr ⟨0, rfl⟩⟩

noncomputable instance instDecEqDist (g : Ctx) : DecidableEq (Dist g) := Classical.decEq _

noncomputable def heldOne (p0 : V3) : Finset (Dist gOne) := {dGrid p0, dMarks}

/-- The occupant's alignment: at the occupant's state, carrying the two distinctions. -/
noncomputable def alignOne (C : NNReal) (hr : Respects C) (p0 : V3) :
    APFB06.OriginalAlignment (InClass C gOne)
      (APFB06.physicalDomain (InClass C gOne) (Delta gOne) (hr gOne)) where
  carrier := APFB01.physicalClass (InClass C gOne) (occ p0)
  carried := (heldOne p0).map
    (APFB06.taskEquiv (InClass C gOne) (Delta gOne) (hr gOne)).symm.toEmbedding
  active := by
    intro t ht
    obtain ⟨D, hD, rfl⟩ := Finset.mem_map.mp ht
    rcases Finset.mem_insert.mp hD with h | h
    · rw [h]
      show decide (APFPaper6.TiedGrid.pairRec (0, 0) p0 false =
        APFPaper6.TiedGrid.pairRec (0, 0) p0 false) = true
      exact decide_eq_true rfl
    · rw [Finset.mem_singleton.mp h]
      show APFMark.Inside.sideAt _ _ 0 (APFMark.Inside.stateOf APFMark.Inside.modulator Finset.univ) = true
      have hs := Classical.choose_spec (APFMark.Inside.modulator.free
        (fun i => decide (i ∈ (Finset.univ : Finset (Fin (APFMark.Inside.modulator.dims.1 + 1)))))) 0
      exact hs.trans (decide_eq_true (Finset.mem_univ _))

def actualJoint (C : NNReal) (hr : Respects C) (p0 : V3) : Set (Sigma fun g : Ctx =>
    APFB06.OriginalAlignment (InClass C g)
      (APFB06.physicalDomain (InClass C g) (Delta g) (hr g))) :=
  {⟨gOne, alignOne C hr p0⟩}

/-- The protocol that keeps a part of what the occupant carries: the pair's reading or nothing on the
grid, the modulator's place or no place on the marks. -/
def pPart (p0 : V3) (wg wm : Bool) : Pr gOne :=
  ⟨pairWord (if wg then (APFPaper6.TiedGrid.pKeep p0).val else (APFPaper6.TiedGrid.pNone (0, 0)).val)
      (if wm then (APFMark.Words.pOf APFMark.Inside.modulator
          (APFMark.Inside.marksAt APFMark.Inside.modulator Finset.univ)).val
        else (APFMark.Words.pOf APFMark.Inside.modulator
          (APFMark.Inside.marksAt APFMark.Inside.modulator ∅)).val),
    ⟨_, by cases wg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact Subtype.property _,
      _, by cases wm <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact Subtype.property _, rfl⟩⟩

/-- The occupant's protocol: both parts. -/
def pKeepOne (p0 : V3) : Pr gOne := pPart p0 true true

/-- A grid field that is nought everywhere. -/
def zeroField : APFPaper6.TwoWaysGrid.JField := fun _ _ => APFPaper6.TwoWaysGrid.zeroJ

/-- The protocol of nothing on either half. -/
def pNoneOne (g : Ctx) : Pr g :=
  ⟨pairWord (APFPaper6.TiedGrid.pNone g.1).val
      (APFMark.Words.pOf g.2 (APFMark.Inside.marksAt g.2 ∅)).val,
    ⟨_, (APFPaper6.TiedGrid.pNone g.1).property, _,
      (APFMark.Words.pOf g.2 (APFMark.Inside.marksAt g.2 ∅)).property, rfl⟩⟩

end APFOne
