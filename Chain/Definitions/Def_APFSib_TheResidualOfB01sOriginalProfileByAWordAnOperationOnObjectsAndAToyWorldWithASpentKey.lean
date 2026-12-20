/-
APF Foundation Ledger — private research, Sib
name: APFSib_TheResidualOfB01sOriginalProfileByAWordAnOperationOnObjectsAndAToyWorldWithASpentKey
title: The residual of B01's original profile by a word, an operation on objects, and a toy world with a spent key
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Builder 536, item 1, on the author's word (22:18 "Yes", to running the predictor on the approved B01's full
 profile; 22:34 "Yes"). The approved profile: Paper 1's whole-word budgeted class Cont (author ruling 2026-11-12),
 as in APFOccupant.OnTheOriginal.Obj. Sib 611's bridge (b00d925) gave the same statements on the word-and-reading
 profile; Auditor 223's premise for its statement 4, one map on one finite set, is kept.
status: definitions only, on any context, fragments, step, resource, calibration and capacity.
statement: Supplied definitions.
 1. residual x v: the words q such that v followed by q belongs to the original profile of x. It is read from the
    start's context g and its capacity: the budget is tested on the whole word, spent prefix included.
 1b. residualOf P v: the same for any profile P of the start; residual x v is residualOf (the original profile of x) v.
 2. RespectsProfiles F: F takes raw possibilities of one original profile to raw possibilities of one profile.
 3. onObj F h: the operation made on B01's original objects.
 4. wordLength, and a toy world (with its one-fragment word toyOne): one context, one fragment, one room, a resource that is the word's length and a
    capacity of one. It is a control, not a claim about any world on file.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_TheOriginalObjectOfARawPossibilityItsB01ClassAndTheReadingOfEachOriginalWordOffItsProfile

set_option autoImplicit false

namespace APFSib.OriginalResidual

open APFPaper1.Continuation APFOccupant.OnTheOriginal

variable {Context : Type} {Frag : Context → Context → Type} {Raw : Context → Type} {R : Context → Type}

/-- 1. The residual of the original profile of `x` by the word `v`. -/
def residual (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g) (calibration : (g : Context) → R g → NNReal)
    (C : Context → NNReal) {g h : Context} (x : Raw g) (v : Word Frag g h) : WordFrom Frag h → Prop :=
  fun q => Cont step resource calibration C g x ⟨q.1, v.append q.2⟩

/-- 1b. The residual of any profile of the start by the word `v`. -/
def residualOf {g h : Context} (P : WordFrom Frag g → Prop) (v : Word Frag g h) : WordFrom Frag h → Prop :=
  fun q => P ⟨q.1, v.append q.2⟩

/-- 2. The operation takes raw possibilities of one original profile to raw possibilities of one profile. -/
def RespectsProfiles (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g) (calibration : (g : Context) → R g → NNReal)
    (C : Context → NNReal) (g : Context) (F : Raw g → Raw g) : Prop :=
  ∀ x y, Cont step resource calibration C g x = Cont step resource calibration C g y →
    Cont step resource calibration C g (F x) = Cont step resource calibration C g (F y)

/-- 3. The operation made on B01's original objects. -/
def onObj (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g) (calibration : (g : Context) → R g → NNReal)
    (C : Context → NNReal) (g : Context) (F : Raw g → Raw g)
    (hF : RespectsProfiles step resource calibration C g F) :
    Obj step resource calibration C g → Obj step resource calibration C g :=
  Quot.map F hF

/-- 4. The length of a word. -/
def wordLength {F : Context → Context → Type} : {g h : Context} → Word F g h → ℕ
  | _, _, Word.nil _ => 0
  | _, _, Word.cons _ w => wordLength w + 1

/-- 4. The toy world's fragments: one kind, from its one context to itself. -/
abbrev ToyFrag : Unit → Unit → Type := fun _ _ => Unit

/-- 4. The toy world's step: every fragment runs. -/
def toyStep : (g h : Unit) → ToyFrag g h → (fun _ : Unit => Unit) g → (fun _ : Unit => Unit) h → Prop :=
  fun _ _ _ _ _ => True

/-- 4. The toy world's resource: the word's length. -/
def toyResource : (g : Unit) → WordFrom ToyFrag g → (fun _ : Unit => ℕ) g := fun _ w => wordLength w.2

/-- 4. The toy world's calibration. -/
def toyCalibration : (g : Unit) → (fun _ : Unit => ℕ) g → NNReal := fun _ n => (n : NNReal)

/-- 4. The toy world's capacity: one. -/
def toyCapacity : Unit → NNReal := fun _ => 1

/-- 4. The toy world's one-fragment word. -/
def toyOne : Word ToyFrag () () := Word.cons () (Word.nil ())

end APFSib.OriginalResidual
