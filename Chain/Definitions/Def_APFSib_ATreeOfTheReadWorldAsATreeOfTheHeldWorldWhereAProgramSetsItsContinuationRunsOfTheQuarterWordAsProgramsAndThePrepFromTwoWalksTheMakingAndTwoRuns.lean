/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_ATreeOfTheReadWorldAsATreeOfTheHeldWorldWhereAProgramSetsItsContinuationRunsOfTheQuarterWordAsProgramsAndThePrepFromTwoWalksTheMakingAndTwoRuns
title: A tree of the world whose meetings are read, as a tree of the world whose meetings are held or read; where a
 program sets its continuation; runs of the quarter word as programs; and the prep from two walks, the making and two
 runs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 17:30 Pacific: "OK, good proceed. Let's get after it goes as far as you can."; 18:12:
 "Try harder". This seat's helper programs (APFSib.HelperProg, row 203), its making (APFSib.MakeProg, row 205), its
 held world (APFSib.HoldWorld), and the builder's runs of the quarter word (APFOne.Reach, pass 309).
status: DEFINITIONS. Names only; nothing is claimed.
statement:
 1. heldOf: a tree of the world whose meetings are read, as a tree of the world whose meetings are held or read.
 2. OnlyAt: from a situation, a program sets its continuation only at ends where a condition holds.
 3. FinalOn: a program told phases has, from a situation, a form whose carriers stay; whose paths told phases send
    every start in a given set to a multiple of the flat resource of those phases; and whose paths told phases, ending
    with each carrier meeting its helper, weigh at least w of every such start.
 3b. diagWeight, frob: the weight of a map of the four numbers on the blocks that keep the carriers' corner, and
    the weight of a map on the helpers.
 4. runP: a run of the quarter word's branches followed on one number; off the run, the end told `fail`.
 5. flatPhases: the phases of a multiple of a flat resource with unit phases, if it is one.
 6. deliverP: after the making, a run for each helper, then the end told the phases the resource then has.
 7. prepP: a walk for the first helper, a walk for the second, the making, and the runs.
 8. beside: the context of a situation and the place one step along the first axis from its place.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheJointFragmentOfTheWorldWhoseMeetingsAreHeldOrReadTreesOnTheJointWithLeavesReadYesOrLabelledAndTheWorldsWeight
import Definitions.Def_APFSib_HelperProgramsTreesOnTheHelpersWithAContinuationAtEachEndToldATagTheirActsMeetingsAndBindsAndTheirFormAtASituation
import Definitions.Def_APFSib_TheMakingAsAHelperProgramXReadingsOnBothHelpersQuarterWordsOnBothTheirMeetingAndAQuarterWordOnTheSecondItsEndToldTheResource
import Definitions.Def_APFSib_TheMeetingRuleOfOnePlaceAndOneContextTriesOfTheCZResourceTreeRetriedWhereTheHelpersDoNotComeHomeAndThePartsAndWeightsAlongOneAndCZ
import Definitions.Def_APFOne_RunsOfTheQuarterWordWhereTheyEndTheMapTheyApplyMonomialMapsTheStepAtTheClassPlacesAndARunForEachOfTheSixMoves

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg APFSib.HoldWorld
  APFSib.ResRetry

namespace APFSib.PrepProg

section Generic

variable {S : Type} {A : S → Type}

/-- 1. A tree of the world whose meetings are read, as a tree of the world whose meetings are held or read. -/
noncomputable def heldOf {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} :
    {s : Fin 4 → S} → TreeM (JAct4 A meets) (jsem4 sem meets) s → TreeM (JAct4H A meets) (jsem4H sem meets) s
  | _, .done s => .done s
  | _, .step s b child => .step s (.inl b) (fun j => heldOf (child j))

/-- 2. From `s`, the program sets its continuation only at ends where `Q` holds: two continuations that agree
there give the same tree. -/
def OnlyAt {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {T : Type} (P : HProg sem meets T) (s : Fin 4 → S)
    (Q : (Fin 4 → S) → Prop) : Prop :=
  ∀ k k' : T → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s, (∀ t s', Q s' → k t s' = k' t s') → P k s = P k' s

/-- 3. From `s`, a program told phases has a form whose carriers stay; whose paths told phases `h` send every start
in `V` to a multiple of the flat resource of `h`, with unit phases; and whose paths told phases, ending with each
carrier meeting its helper, weigh at least `w` of every start in `V`. -/
def FinalOn {sem : ∀ s, A s → Inst S} {meets : S → S → Bool}
    (P : HProg sem meets (Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)))) (s : Fin 4 → S) (w : ℝ)
    (V : (Fin 2 × Fin 2 → ℂ) → Prop) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (tag : ι → Option ((Fin 2 → ℂ) × (Fin 2 → ℂ))) (endS : ι → Fin 4 → S)
    (K : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
    PFormAt P s ι tag endS K ∧ (∀ p, endS p 0 = s 0 ∧ endS p 1 = s 1) ∧
    (∀ p h, tag p = some h → (∀ x, ‖h.1 x‖ = 1) ∧ (∀ y, ‖h.2 y‖ = 1) ∧
      ∀ v, V v → ∃ c : ℂ, K p *ᵥ v = c • flatRes h.1 h.2) ∧
    ∀ v, V v → w * startWeight v ≤ ∑ p, if (tag p).isSome = true ∧ meets (endS p 0) (endS p 2) = true ∧
      meets (endS p 1) (endS p 3) = true then startWeight (K p *ᵥ v) else 0

/-- 3. The weight of a map on the four numbers' corners on the blocks that keep the carriers' corner. -/
noncomputable def diagWeight (M : Matrix W4 W4 ℂ) : ℝ :=
  ∑ c : Fin 2 × Fin 2, ∑ h : Fin 2 × Fin 2, ∑ h' : Fin 2 × Fin 2, Complex.normSq (M (c, h) (c, h'))

/-- 3. The weight of a map on the helpers' corners: the sum of its entries' squared sizes. -/
noncomputable def frob (K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℝ := ∑ h, ∑ h', Complex.normSq (K h h')

end Generic

section TheOneWorld

open APFSib.WorldInst APFOne.Reach APFPaper6.TurnRule3

/-- 4. A run of the quarter word's branches followed on number `i`, then `D`; off the run, the end told `fail`. -/
noncomputable def runP (sem : (s : Sit) → Fin 4 → Inst Sit) (meets : Sit → Sit → Bool) {T : Type} (i : Fin 4)
    (fail : T) (D : HProg sem meets T) : List (Fin 32) → HProg sem meets T
  | [] => D
  | j :: js => hact i (fun _ => (2 : Fin 4))
      (fun _ j' => if j'.val = j.val then runP sem meets i fail D js else hret fail)

open Classical in
/-- 5. The phases of a multiple of a flat resource with unit phases, if the vector is one. -/
noncomputable def flatPhases (φ : Fin 2 × Fin 2 → ℂ) : Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)) :=
  if h : ∃ u : (Fin 2 → ℂ) × (Fin 2 → ℂ), (∀ x, ‖u.1 x‖ = 1) ∧ (∀ y, ‖u.2 y‖ = 1) ∧
      ∃ c : ℂ, φ = c • flatRes u.1 u.2 then some (Classical.choose h) else none

/-- 6. After the making has told the resource `ψ`: the run `ra` on the first helper, the run `rb` on the second, then
the end told the phases the resource then has. -/
noncomputable def deliverP (sem : (s : Sit) → Fin 4 → Inst Sit) (ra rb : (Fin 4 → Sit) → List (Fin 32))
    (ψ : Fin 2 × Fin 2 → ℂ) : HProg sem oneWorldMeets (Option ((Fin 2 → ℂ) × (Fin 2 → ℂ))) :=
  fun k s => runP sem oneWorldMeets 2 none
    (runP sem oneWorldMeets 3 none
      (hret (flatPhases (APFTarget.kron (qMap (s 2) (ra s)) (qMap (s 3) (rb s)) *ᵥ ψ))) (rb s)) (ra s) k s

/-- 7. The prep: a walk for the first helper; where it is told good, a walk for the second; where that is told good,
the making; where the making tells a resource, the runs. Elsewhere the end is told nothing. -/
noncomputable def prepP (sem : (s : Sit) → Fin 4 → Inst Sit)
    (Wa Wb : (Fin 4 → Sit) → HProg sem oneWorldMeets Bool) (ra rb : (Fin 4 → Sit) → List (Fin 32)) :
    HProg sem oneWorldMeets (Option ((Fin 2 → ℂ) × (Fin 2 → ℂ))) :=
  fun k s => hbind (Wa s) (fun oka => if oka = true then
      hbind (Wb s) (fun okb => if okb = true then
        hbind (APFSib.MakeProg.makeP sem oneWorldMeets) (fun m => m.elim (hret none) (deliverP sem ra rb))
      else hret none)
    else hret none) k s

/-- 8. The context of a situation, and the place one step along the first axis from its place. -/
def beside (c : Sit) : Fin 3 × V3 := (c.2.1, APFOne.TubeForm.vadd c.2.2 ⟨1, 0, 0⟩)

end TheOneWorld

end APFSib.PrepProg
