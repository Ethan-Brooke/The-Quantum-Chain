/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_TheSourceDataAndDeclaredFormsOfTheSignedOneWorld
title: Step 4: the source data of the signed one world, its distinctions being the one world's read with the links forgotten, renamed one to one to the one world's; what reads them; the occupant, its alignment and the actual joint; and seven of the declared forms said of it
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 07:29 Pacific: "Proceed", to step 4 (note of pass 235). Def_APFOne_TheSourceDataOfTheOneWorld.
 Def_APFOne_TheEightDeclaredFormsOfTheOneWorld (SevenHold, said of the one world).
 Def_APFOne_TheSignedOneWorldTheSignVariantAndTheWorldOfMarksJoined.
status: SUPPLIED definitions. The signed one world keeps the one world's contexts, fragments, records,
 protocols, what a protocol maintains, bills and capacity. Its distinctions are the one world's, read with the
 links forgotten; they are renamed one to one to the one world's, and a set of records is sufficient for one,
 and is used for it, exactly as for the one world's it renames to. The occupant sits at even links.
statement: in words.
 1. forgetO: a signed one world state with its links forgotten.
 2. DeltaO, DistO: the signed one world's distinctions, the one world's read with the links forgotten.
 3. pullO, renameO: a one world distinction read so, and the renaming of the signed one world's
    distinctions to the one world's, one to one.
 4. suffO, usesO: sufficient and used, as for the one world's distinction it renames to.
 5. RespectsO: each distinction fixed by what can follow.
 6. occO, heldOneO, alignOneO, actualJointO: the occupant at even links, its two distinctions, its
    alignment and the actual joint.
 7. SevenHoldO: B01, B02, B03, B04, B06, B07a and B07b said of the signed one world, as SevenHold says them
    of the one world.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheSignedOneWorldTheSignVariantAndTheWorldOfMarksJoined
import Definitions.Def_APFOne_TheEightDeclaredFormsOfTheOneWorld

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFOne.Signed

/-- 1. A signed one world state with its links forgotten. -/
def forgetO {g : APFOne.Ctx} (x : StO g) : APFOne.St g := (x.1.1, x.2)

/-- 2. The signed one world's distinctions: the one world's, read with the links forgotten. -/
def DeltaO (g : APFOne.Ctx) (f : StO g → Bool) : Prop :=
  ∃ D : APFOne.Dist g, f = fun x => D.val (forgetO x)

abbrev DistO (g : APFOne.Ctx) : Type := {f : StO g → Bool // DeltaO g f}

noncomputable instance instDecEqDistO (g : APFOne.Ctx) : DecidableEq (DistO g) := Classical.decEq _

/-- 3. A one world distinction read with the links forgotten. -/
def pullO (g : APFOne.Ctx) (D : APFOne.Dist g) : DistO g := ⟨fun x => D.val (forgetO x), D, rfl⟩

/-- The renaming of the signed one world's distinctions to the one world's, one to one. -/
noncomputable def renameO (g : APFOne.Ctx) : DistO g ≃ APFOne.Dist g :=
  (Equiv.ofBijective (pullO g) ⟨fun D1 D2 h => by
      apply Subtype.ext
      funext x
      exact congrFun (congrArg Subtype.val h) (evenO x),
    fun D => by
      obtain ⟨f, D1, rfl⟩ := D
      exact ⟨D1, rfl⟩⟩).symm

/-- 4. Sufficient and used, as for the one world's distinction it renames to. -/
def suffO (g : APFOne.Ctx) (p : APFOne.Pr g) (s : Set (APFOne.Rec g)) (D : DistO g) : Prop :=
  APFOne.suff g p s (renameO g D)

def usesO (g : APFOne.Ctx) (p : APFOne.Pr g) (D : DistO g) (s : Set (APFOne.Rec g)) : Prop :=
  APFOne.uses g p (renameO g D) s

/-- 5. Each distinction of each context fixed by what can follow. -/
abbrev RespectsO (C : NNReal) : Prop :=
  ∀ (g : APFOne.Ctx) (D : DistO g) (x y : StO g), InClassO C g x = InClassO C g y → D.val x = D.val y

/-- 6. The occupant at even links. -/
noncomputable def occO (p0 : V3) : StO APFOne.gOne := evenO (APFOne.occ p0)

/-- The occupant's two distinctions. -/
noncomputable def heldOneO (p0 : V3) : Finset (DistO APFOne.gOne) :=
  (APFOne.heldOne p0).map (renameO APFOne.gOne).symm.toEmbedding

/-- The occupant's alignment: at the occupant's state, carrying its two distinctions. -/
noncomputable def alignOneO (C : NNReal) (hr : RespectsO C) (p0 : V3) :
    APFB06.OriginalAlignment (InClassO C APFOne.gOne)
      (APFB06.physicalDomain (InClassO C APFOne.gOne) (DeltaO APFOne.gOne) (hr APFOne.gOne)) where
  carrier := APFB01.physicalClass (InClassO C APFOne.gOne) (occO p0)
  carried := (heldOneO p0).map
    (APFB06.taskEquiv (InClassO C APFOne.gOne) (DeltaO APFOne.gOne) (hr APFOne.gOne)).symm.toEmbedding
  active := by
    intro t ht
    obtain ⟨D, hD, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨D1, hD1, rfl⟩ := Finset.mem_map.mp hD
    rcases Finset.mem_insert.mp hD1 with h | h
    · rw [h]
      show decide (APFPaper6.TiedGrid.pairRec (0, 0) p0 false =
        APFPaper6.TiedGrid.pairRec (0, 0) p0 false) = true
      exact decide_eq_true rfl
    · rw [Finset.mem_singleton.mp h]
      show APFMark.Inside.sideAt _ _ 0 (APFMark.Inside.stateOf APFMark.Inside.modulator Finset.univ) = true
      have hs := Classical.choose_spec (APFMark.Inside.modulator.free
        (fun i => decide (i ∈ (Finset.univ : Finset (Fin (APFMark.Inside.modulator.dims.1 + 1)))))) 0
      exact hs.trans (decide_eq_true (Finset.mem_univ _))

/-- The actual joint: the occupant's alignment. -/
noncomputable def actualJointO (C : NNReal) (hr : RespectsO C) (p0 : V3) : Set (Sigma fun g : APFOne.Ctx =>
    APFB06.OriginalAlignment (InClassO C g) (APFB06.physicalDomain (InClassO C g) (DeltaO g) (hr g))) :=
  {⟨APFOne.gOne, alignOneO C hr p0⟩}

/-- 7. Seven of the declared forms said of the signed one world, in every context. -/
def SevenHoldO (C : NNReal) (hr : RespectsO C) (p0 : V3) : Prop :=
  (∀ g : APFOne.Ctx, APF_B01_DeclaredInput (InClassO C g)
      (fun (f : APFB01.PhysicalState (InClassO C g) → Prop) (x : StO g) =>
        f (APFB01.physicalClass (InClassO C g) x))
      (fun (f : APFB01.PhysicalState (InClassO C g) → Prop) (x : StO g) =>
        f (APFB01.physicalClass (InClassO C g) x))
      (fun (f : APFB01.PhysicalState (InClassO C g) → Prop) (x : StO g) =>
        f (APFB01.physicalClass (InClassO C g) x))
      (fun (f : APFB01.PhysicalState (InClassO C g) → Prop) (x : StO g) =>
        f (APFB01.physicalClass (InClassO C g) x))) ∧
    APFB02.B02SourceMeaning (Context := APFOne.Ctx) (X := StO) (Q := fun g => WordFrom APFOne.Fr g)
      (P := fun g => {p : WordFrom APFOne.Fr g // p ∈ APFOne.protocols g}) (Record := APFOne.Rec)
      (InClassO C) DeltaO APFOne.maint suffO usesO ∧
    APFB03.B03TaskCost (Context := APFOne.Ctx) (D := fun g => {f : StO g → Bool // DeltaO g f})
      (P := fun g => {p : WordFrom APFOne.Fr g // p ∈ APFOne.protocols g}) (R := APFOne.Res)
      (Record := APFOne.Rec) APFOne.wholeRes APFOne.calibration APFOne.maint suffO usesO ∧
    APFB04.B04FiniteCapacity (Context := APFOne.Ctx) (fun g => ((APFOne.cap C g : NNReal) : ℝ)) ∧
    APFB06.AmendedB06_20260914 (InClassO C)
      (fun g => APFB06.physicalDomain (InClassO C g) (DeltaO g) (hr g)) APFOne.protocols
      (fun g => APFB06.extensionalJoint (APFOne.maint g)
        (fun p s t => suffO g p s (APFB06.taskEquiv (InClassO C g) (DeltaO g) (hr g) t))
        (fun p t s => usesO g p (APFB06.taskEquiv (InClassO C g) (DeltaO g) (hr g) t) s))
      APFOne.wholeRes APFOne.calibration (APFOne.cap C) (actualJointO C hr p0) ∧
    APFB07a.A2Selection (Interface := APFOne.Ctx)
      (Configuration := fun g => APFB01.PhysicalState (InClassO C g))
      (fun g s => s = APFB01.physicalClass (InClassO C g) (evenO (APFOne.occAt p0 g))) (fun _ _ => (1 : ℝ))
      (fun g => APFB01.physicalClass (InClassO C g) (evenO (APFOne.occAt p0 g))) ∧
    APFB07b.BWUniqueMinimum (Interface := APFOne.Ctx)
      (Configuration := fun g => APFB01.PhysicalState (InClassO C g))
      (fun g s => s = APFB01.physicalClass (InClassO C g) (evenO (APFOne.occAt p0 g))) (fun _ _ => (1 : ℝ))

end APFOne.Signed
