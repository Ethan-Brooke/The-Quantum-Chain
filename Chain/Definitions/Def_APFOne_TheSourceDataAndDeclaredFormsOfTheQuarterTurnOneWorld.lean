/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_TheSourceDataAndDeclaredFormsOfTheQuarterTurnOneWorld
title: Call 33 as amended, step 4: the source data of the quarter-turn one world, its distinctions being the one world's read with the links forgotten, renamed one to one to the one world's; what reads them; the occupant, its alignment and the actual joint; and seven of the declared forms said of it
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 07:48 Pacific: "Yes". Def_APFOne_TheSourceDataAndDeclaredFormsOfTheSignedOneWorld
 (pass 236), whose definitions are carried here word for word to the quarter-turn one world.
 Def_APFOne_TheQuarterTurnOneWorldAWaysNumberTurnedPlaceByPlaceAndTicksThatReadQuarterTurnLinks.
status: SUPPLIED definitions. The quarter-turn one world keeps the one world's contexts, fragments, records,
 protocols, what a protocol maintains, bills and capacity. Its distinctions are the one world's, read with
 the links forgotten; they are renamed one to one to the one world's, and a set of records is sufficient for
 one, and is used for it, exactly as for the one world's it renames to. The occupant sits at links of count
 nought.
statement: in words.
 1. forgetQ: a quarter-turn one world state with its links forgotten.
 2. DeltaQ, DistQ: its distinctions, the one world's read with the links forgotten.
 3. pullQ, renameQ: a one world distinction read so, and the renaming to the one world's, one to one.
 4. suffQ, usesQ: sufficient and used, as for the one world's distinction it renames to.
 5. RespectsQ: each distinction fixed by what can follow.
 6. occQ, heldOneQ, alignOneQ, actualJointQ: the occupant at links of count nought, its two distinctions,
    its alignment and the actual joint.
 7. SevenHoldQ: B01, B02, B03, B04, B06, B07a and B07b said of the quarter-turn one world.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheQuarterTurnOneWorldAWaysNumberTurnedPlaceByPlaceAndTicksThatReadQuarterTurnLinks
import Definitions.Def_APFOne_TheEightDeclaredFormsOfTheOneWorld

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFOne.Quarter

/-- 1. A quarter-turn one world state with its links forgotten. -/
def forgetQ {g : APFOne.Ctx} (x : StQ g) : APFOne.St g := (x.1.1, x.2)

/-- 2. The quarter-turn one world's distinctions: the one world's, read with the links forgotten. -/
def DeltaQ (g : APFOne.Ctx) (f : StQ g → Bool) : Prop :=
  ∃ D : APFOne.Dist g, f = fun x => D.val (forgetQ x)

abbrev DistQ (g : APFOne.Ctx) : Type := {f : StQ g → Bool // DeltaQ g f}

noncomputable instance instDecEqDistQ (g : APFOne.Ctx) : DecidableEq (DistQ g) := Classical.decEq _

/-- 3. A one world distinction read with the links forgotten. -/
def pullQ (g : APFOne.Ctx) (D : APFOne.Dist g) : DistQ g := ⟨fun x => D.val (forgetQ x), D, rfl⟩

/-- The renaming of the quarter-turn one world's distinctions to the one world's, one to one. -/
noncomputable def renameQ (g : APFOne.Ctx) : DistQ g ≃ APFOne.Dist g :=
  (Equiv.ofBijective (pullQ g) ⟨fun D1 D2 h => by
      apply Subtype.ext
      funext x
      exact congrFun (congrArg Subtype.val h) (evenQO x),
    fun D => by
      obtain ⟨f, D1, rfl⟩ := D
      exact ⟨D1, rfl⟩⟩).symm

/-- 4. Sufficient and used, as for the one world's distinction it renames to. -/
def suffQ (g : APFOne.Ctx) (p : APFOne.Pr g) (s : Set (APFOne.Rec g)) (D : DistQ g) : Prop :=
  APFOne.suff g p s (renameQ g D)

def usesQ (g : APFOne.Ctx) (p : APFOne.Pr g) (D : DistQ g) (s : Set (APFOne.Rec g)) : Prop :=
  APFOne.uses g p (renameQ g D) s

/-- 5. Each distinction of each context fixed by what can follow. -/
abbrev RespectsQ (C : NNReal) : Prop :=
  ∀ (g : APFOne.Ctx) (D : DistQ g) (x y : StQ g), InClassQO C g x = InClassQO C g y → D.val x = D.val y

/-- 6. The occupant at even links. -/
noncomputable def occQ (p0 : V3) : StQ APFOne.gOne := evenQO (APFOne.occ p0)

/-- The occupant's two distinctions. -/
noncomputable def heldOneQ (p0 : V3) : Finset (DistQ APFOne.gOne) :=
  (APFOne.heldOne p0).map (renameQ APFOne.gOne).symm.toEmbedding

/-- The occupant's alignment: at the occupant's state, carrying its two distinctions. -/
noncomputable def alignOneQ (C : NNReal) (hr : RespectsQ C) (p0 : V3) :
    APFB06.OriginalAlignment (InClassQO C APFOne.gOne)
      (APFB06.physicalDomain (InClassQO C APFOne.gOne) (DeltaQ APFOne.gOne) (hr APFOne.gOne)) where
  carrier := APFB01.physicalClass (InClassQO C APFOne.gOne) (occQ p0)
  carried := (heldOneQ p0).map
    (APFB06.taskEquiv (InClassQO C APFOne.gOne) (DeltaQ APFOne.gOne) (hr APFOne.gOne)).symm.toEmbedding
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
noncomputable def actualJointQ (C : NNReal) (hr : RespectsQ C) (p0 : V3) : Set (Sigma fun g : APFOne.Ctx =>
    APFB06.OriginalAlignment (InClassQO C g) (APFB06.physicalDomain (InClassQO C g) (DeltaQ g) (hr g))) :=
  {⟨APFOne.gOne, alignOneQ C hr p0⟩}

/-- 7. Seven of the declared forms said of the quarter-turn one world, in every context. -/
def SevenHoldQ (C : NNReal) (hr : RespectsQ C) (p0 : V3) : Prop :=
  (∀ g : APFOne.Ctx, APF_B01_DeclaredInput (InClassQO C g)
      (fun (f : APFB01.PhysicalState (InClassQO C g) → Prop) (x : StQ g) =>
        f (APFB01.physicalClass (InClassQO C g) x))
      (fun (f : APFB01.PhysicalState (InClassQO C g) → Prop) (x : StQ g) =>
        f (APFB01.physicalClass (InClassQO C g) x))
      (fun (f : APFB01.PhysicalState (InClassQO C g) → Prop) (x : StQ g) =>
        f (APFB01.physicalClass (InClassQO C g) x))
      (fun (f : APFB01.PhysicalState (InClassQO C g) → Prop) (x : StQ g) =>
        f (APFB01.physicalClass (InClassQO C g) x))) ∧
    APFB02.B02SourceMeaning (Context := APFOne.Ctx) (X := StQ) (Q := fun g => WordFrom APFOne.Fr g)
      (P := fun g => {p : WordFrom APFOne.Fr g // p ∈ APFOne.protocols g}) (Record := APFOne.Rec)
      (InClassQO C) DeltaQ APFOne.maint suffQ usesQ ∧
    APFB03.B03TaskCost (Context := APFOne.Ctx) (D := fun g => {f : StQ g → Bool // DeltaQ g f})
      (P := fun g => {p : WordFrom APFOne.Fr g // p ∈ APFOne.protocols g}) (R := APFOne.Res)
      (Record := APFOne.Rec) APFOne.wholeRes APFOne.calibration APFOne.maint suffQ usesQ ∧
    APFB04.B04FiniteCapacity (Context := APFOne.Ctx) (fun g => ((APFOne.cap C g : NNReal) : ℝ)) ∧
    APFB06.AmendedB06_20260914 (InClassQO C)
      (fun g => APFB06.physicalDomain (InClassQO C g) (DeltaQ g) (hr g)) APFOne.protocols
      (fun g => APFB06.extensionalJoint (APFOne.maint g)
        (fun p s t => suffQ g p s (APFB06.taskEquiv (InClassQO C g) (DeltaQ g) (hr g) t))
        (fun p t s => usesQ g p (APFB06.taskEquiv (InClassQO C g) (DeltaQ g) (hr g) t) s))
      APFOne.wholeRes APFOne.calibration (APFOne.cap C) (actualJointQ C hr p0) ∧
    APFB07a.A2Selection (Interface := APFOne.Ctx)
      (Configuration := fun g => APFB01.PhysicalState (InClassQO C g))
      (fun g s => s = APFB01.physicalClass (InClassQO C g) (evenQO (APFOne.occAt p0 g))) (fun _ _ => (1 : ℝ))
      (fun g => APFB01.physicalClass (InClassQO C g) (evenQO (APFOne.occAt p0 g))) ∧
    APFB07b.BWUniqueMinimum (Interface := APFOne.Ctx)
      (Configuration := fun g => APFB01.PhysicalState (InClassQO C g))
      (fun g s => s = APFB01.physicalClass (InClassQO C g) (evenQO (APFOne.occAt p0 g))) (fun _ _ => (1 : ℝ))

end APFOne.Quarter
