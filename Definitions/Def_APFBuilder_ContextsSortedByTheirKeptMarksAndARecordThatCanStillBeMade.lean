/-
name: APFBuilder_ContextsSortedByTheirKeptMarksAndARecordThatCanStillBeMade
title: Contexts sorted by their kept marks, and a record that can still be made
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Closet builder/571 to builder/595 (MSG builder 571 to 595), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. heldAt: the contexts whose kept marks tell a given point.
 2. ARecordCanStillBeMade: after any word that keeps no record, some word that keeps one still runs in budget.
 3. writeWire: the wire that draws a mark in every listed cell.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_four_ends_on_families_with_no_member_repeated_the_number_sum_one_drawing_K3_at_a_place_and_the_fields_end_so_call_24_is_not_reached
import Theorems.Thm_APFPaper5_K2_the_three_closure_facts_derived
import Definitions.Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld
import Definitions.Def_APFOccupant_TheOriginalObjectOfARawPossibilityItsB01ClassAndTheReadingOfEachOriginalWordOffItsProfile
import Definitions.Def_APFTwoG_MarkAndMakingOnTheTwoGaussianNumber

set_option autoImplicit false

namespace Builder.CallsAsReadings584

section Field

open APFOccupant.AnyRings APFSib.NoRepeats APFPaper5.K1.SideAndRing

variable {n : ℕ} {M Pt : Type*} [DecidableEq Pt]

/-- The contexts of `W` whose kept marks tell the point `p`. -/
def heldAt (tell : M → Pt) (W : Finset (M × CtxN n)) (p : Pt) : SetFamily n :=
  (W.filter fun c => tell c.1 = p).image Prod.snd

end Field

section Records

open APFPaper1.Continuation

universe uC uF uX uK

variable {Context : Type uC} {Frag : Context → Context → Type uF} {Raw : Context → Type uX}

variable {Rec : Context → Type uK} [∀ g, DecidableEq (Rec g)]

/-- After any word that keeps no record, some record can still be made. -/
def ARecordCanStillBeMade (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (keptFrag : (g h k : Context) → Frag h k → Finset (Rec g))
    (calibration : (g : Context) → Finset (Rec g) → NNReal) (C : Context → NNReal) (g : Context) : Prop :=
  ∀ (x : Raw g) (w : WordFrom Frag g),
    Cont step (fun g w => keptByFragments keptFrag g w.2) calibration C g x w →
    keptByFragments keptFrag g w.2 = ∅ →
    ∃ (k : Context) (u : Word Frag w.1 k),
      Cont step (fun g w => keptByFragments keptFrag g w.2) calibration C g x ⟨k, w.2.append u⟩ ∧
        keptByFragments keptFrag g (w.2.append u) ≠ ∅

end Records

section OneWorld

open APFPaper1.Continuation APFOne LawsOfForm

open APFMark.Inside (Wire runWire sideAt canChangeSide drawCell)

/-- The wire that draws a mark in every listed cell and leaves the rest. -/
def writeWire (b : MCtx) : Wire b.dims :=
  (fun _ => Expr.cross Expr.blank, fun j => Expr.var (b.dims.1 + 1 + j.val))

end OneWorld

end Builder.CallsAsReadings584
