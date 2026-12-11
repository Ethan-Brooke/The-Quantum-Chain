import Definitions.Def_APFB06_RecordBill
import Definitions.Def_APFB06_ExtensionalJoint

/-! The parts of the certified B06 process form used for the original
occupant's record score. The claimant of an admission and the drawer of the
whole family are the same protocol. Price is the existing Foundation tariff. -/
set_option autoImplicit false

namespace APFB06
open APFPaper1.Continuation

def OccupantScoreClauses
    {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
    [∀ g, DecidableEq (Record g)]
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g)
    (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
    (D : (g : Context) → Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
    (protocols : (g : Context) → Set (WordFrom Frag g))
    (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) →
      Set {p // p ∈ protocols g})
    (actualJoint : Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
      Task (Cont step resource calibration C g) (D g) → Prop)
    (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
      Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)
    (tested : (g : Context) → Task (Cont step resource calibration C g) (D g) → Prop)
    (epsilon : Context → ℝ) : Prop :=
  let kept := fun g (p : {q // q ∈ protocols g}) =>
    (↑(keptByFragments keptFrag g p.val.2) : Set (Record g))
  let serves := fun g => Serves (kept g) (sufficient g) (usesToRealize g)
  let draws := fun g p d => ∃ s : Set (Record g),
    s ⊆ kept g p ∧ sufficient g p s d ∧ usesToRealize g p d s
  let exactFamily := fun g p (S : Finset (Task (Cont step resource calibration C g) (D g))) =>
    serves g p S ∧ ∀ d, tested g d → draws g p d → d ∈ S
  (∃ o : Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g),
    o ∈ actualJoint ∧ o.2.carried.Nonempty ∧
    originalCost (J o.1) (fun p : {p // p ∈ protocols o.1} => resource o.1 p.val)
      (calibration o.1) o.2.carried ≤ (C o.1 : ENNReal) ∧
    ∃ p : {q // q ∈ protocols o.1}, p ∈ J o.1 o.2.carried ∧
      (∃ x : Raw o.1, Cont step resource calibration C o.1 x p.val) ∧
      exactFamily o.1 p o.2.carried ∧
      ∀ S ⊆ o.2.carried, ∃ q, exactFamily o.1 q S) ∧
  (∀ g, (∃ recordOf : Task (Cont step resource calibration C g) (D g) → Set (Record g),
    ∀ p d, draws g p d ↔ recordOf d ⊆ kept g p) ∧
    ∀ p r, r ∈ kept g p → ∃ S : Finset (Task (Cont step resource calibration C g) (D g)),
      S.Nonempty ∧ (∀ d ∈ S, tested g d) ∧ serves g p S ∧
      ∀ q, serves g q S → r ∈ kept g q) ∧
  RecordBill resource calibration keptFrag epsilon

end APFB06
