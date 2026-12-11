/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFOne_TheOccupantWhereTheCoupledStepLives
title: The occupant where the coupled step lives: at the grid's first context and the marks' two modulators, a pair tied at a place and both modulators' places marked, carrying the pair's record and both places' sides
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 20:14 Pacific time: "Let’s get these all fixed then move on". A
 direction. No ruling. The pattern is pass 220's occupant at the modulator (Def_APFOne_TheSourceDataOfTheOneWorld),
 moved to the context of two modulators, where the coupled step of pass 218 lives.
status: SUPPLIED definitions. Choice: the occupant sits at the grid's first context and the two modulators,
 as a pair tied at a place and both places marked, and carries three distinctions: the pair's record of the
 side opposed at that place, and the sides of the two places. No declared input is consumed.
statement: gTwo; occTwo; dGridTwo; dMarksTwo; heldTwo; alignTwo; actualJointTwo; pPartTwo; pKeepTwo.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFOne_TheSourceDataOfTheOneWorld

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFOne

/-- The context where the coupled step lives: the grid's first context and the two modulators. -/
abbrev gTwo : Ctx := ((0, 0), APFMark.Inside.twoModulators)

/-- Where the occupant sits there: a pair tied at `p0`, and both modulators' places marked. -/
noncomputable def occTwo (p0 : V3) : St gTwo :=
  (APFPaper6.TiedGrid.occ p0, APFMark.Inside.stateOf APFMark.Inside.twoModulators Finset.univ)

/-- The grid distinction the occupant carries there: the pair's record of the side opposed at `p0`. -/
def dGridTwo (p0 : V3) : Dist gTwo := ⟨gridSide gTwo (Sum.inr (p0, false)), Or.inl ⟨_, rfl⟩⟩

/-- The marks distinctions the occupant carries there: the side of each modulator's place. -/
def dMarksTwo (i : Fin (APFMark.Inside.twoModulators.dims.1 + 1)) : Dist gTwo :=
  ⟨marksSide gTwo i, Or.inr ⟨i, rfl⟩⟩

/-- What the occupant carries there: the pair's distinction and both places' sides. -/
noncomputable def heldTwo (p0 : V3) : Finset (Dist gTwo) :=
  insert (dGridTwo p0) (Finset.univ.image dMarksTwo)

/-- The occupant's alignment there: at the occupant's state, carrying the three distinctions. -/
noncomputable def alignTwo (C : NNReal) (hr : Respects C) (p0 : V3) :
    APFB06.OriginalAlignment (InClass C gTwo)
      (APFB06.physicalDomain (InClass C gTwo) (Delta gTwo) (hr gTwo)) where
  carrier := APFB01.physicalClass (InClass C gTwo) (occTwo p0)
  carried := (heldTwo p0).map
    (APFB06.taskEquiv (InClass C gTwo) (Delta gTwo) (hr gTwo)).symm.toEmbedding
  active := by
    intro t ht
    obtain ⟨D, hD, rfl⟩ := Finset.mem_map.mp ht
    rcases Finset.mem_insert.mp hD with h | h
    · rw [h]
      show decide (APFPaper6.TiedGrid.pairRec (0, 0) p0 false =
        APFPaper6.TiedGrid.pairRec (0, 0) p0 false) = true
      exact decide_eq_true rfl
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      show APFMark.Inside.sideAt _ _ i
        (APFMark.Inside.stateOf APFMark.Inside.twoModulators Finset.univ) = true
      have hs := Classical.choose_spec (APFMark.Inside.twoModulators.free
        (fun j => decide (j ∈ (Finset.univ :
          Finset (Fin (APFMark.Inside.twoModulators.dims.1 + 1)))))) i
      exact hs.trans (decide_eq_true (Finset.mem_univ _))

/-- The alignments, with the occupant where the coupled step lives. -/
def actualJointTwo (C : NNReal) (hr : Respects C) (p0 : V3) : Set (Sigma fun g : Ctx =>
    APFB06.OriginalAlignment (InClass C g)
      (APFB06.physicalDomain (InClass C g) (Delta g) (hr g))) :=
  {⟨gTwo, alignTwo C hr p0⟩}

/-- The protocol that keeps a part of what the occupant carries there: the pair's reading or nothing on
the grid, and the places of `H` on the marks. -/
def pPartTwo (p0 : V3) (wg : Bool) (H : Finset (Fin (APFMark.Inside.twoModulators.dims.1 + 1))) :
    Pr gTwo :=
  ⟨pairWord (if wg then (APFPaper6.TiedGrid.pKeep p0).val else (APFPaper6.TiedGrid.pNone (0, 0)).val)
      (APFMark.Words.pOf APFMark.Inside.twoModulators
        (APFMark.Inside.marksAt APFMark.Inside.twoModulators H)).val,
    ⟨_, by cases wg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact Subtype.property _,
      _, Subtype.property _, rfl⟩⟩

/-- The occupant's protocol there: the pair's reading and both places. -/
def pKeepTwo (p0 : V3) : Pr gTwo := pPartTwo p0 true Finset.univ

end APFOne
