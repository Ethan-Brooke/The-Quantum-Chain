import Definitions.Def_APFPaper1_KeptByFragments
import Definitions.Def_APF_B06_DeclaredInput

/-! Sentence 7 of Foundation Inputs 2026-11-28.1, B06. The tariff uses each
complete word's resource and the original calibration of its starting context.
The shared fragment ledger counts a record once, including across fragments.
This predicate names the price clause alone. -/
set_option autoImplicit false

namespace APFB06
open APFPaper1.Continuation

def RecordBill {Context : Type*} {Frag : Context → Context → Type*}
    {R Record : Context → Type*} [∀ g, DecidableEq (Record g)]
    (resource : (g : Context) → WordFrom Frag g → R g)
    (calibration : (g : Context) → R g → NNReal)
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (epsilon : Context → ℝ) : Prop :=
  ∀ g, 0 < epsilon g ∧ ∀ w : WordFrom Frag g,
    (calibration g (resource g w) : ℝ) =
      epsilon g * ((keptByFragments keptFrag g w.2).card : ℝ)

/-- The occupied-alignment and price clauses of the same declared B06 input
in revision 2026-11-28.1. The source's original joint class, witnessed
protocol, resource, calibration and capacity use the same complete words as
the record bill. This interface has no clause about changes to recorded facts. -/
def OccupancyAndRecordBill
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
    (epsilon : Context → ℝ) : Prop :=
  AmendedB06_20260914 (Cont step resource calibration C) D protocols J
    (fun g p => resource g p.val) calibration C actualJoint ∧
    RecordBill resource calibration keptFrag epsilon

end APFB06
