import Definitions.Def_APFB06_RecordBill

/-! The record assignment and the protocol drawing no tested distinction, on the
same words as B06 occupancy and price. These are the certified per-context
clauses of the November 28 basis needed for positive singleton cost. -/
set_option autoImplicit false
namespace APFB06
open APFPaper1.Continuation

def RecordServiceAndBill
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
  OccupancyAndRecordBill step resource calibration C D protocols J actualJoint keptFrag epsilon ∧
  ∀ g, let maintained := fun q : {p // p ∈ protocols g} =>
          (↑(keptByFragments keptFrag g q.val.2) : Set (Record g))
       let draws := fun q d => ∃ s : Set (Record g),
          s ⊆ maintained q ∧ sufficient g q s d ∧ usesToRealize g q d s
       (∃ recordOf : Task (Cont step resource calibration C g) (D g) → Set (Record g),
          ∀ q d, draws q d ↔ recordOf d ⊆ maintained q) ∧
       ∃ q0, ∀ d, tested g d → ¬ draws q0 d

end APFB06
