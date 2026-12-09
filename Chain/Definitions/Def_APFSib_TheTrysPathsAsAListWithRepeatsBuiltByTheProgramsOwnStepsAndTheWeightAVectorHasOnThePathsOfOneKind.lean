/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_TheTrysPathsAsAListWithRepeatsBuiltByTheProgramsOwnStepsAndTheWeightAVectorHasOnThePathsOfOneKind
title: The try's paths as a list with repeats, built by the program's own steps, and the weight a vector has on
 the paths of one kind
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 07:01 Pacific: "Proceed". This seat's NOTE of 07:15, section 4 (the plan for the
 weight). Row 221's Def (WFormAt, followP, readP, undoP, tryP, TryTag, Quiet).
status: DEFINITIONS. Number 3 is the helper. A path is a tag, an end and a map on the four numbers' corners.
statement:
 1. HasPaths P s m: from s, P has a form whose paths, counted with repeats, are m.
 2. after X x: the path x with the map X done first.
 3. followM, readM, undoM, tryM: the paths of followP, readP, undoP and tryP, built by the same steps.
 4. wt ψ: the weight of a vector on the corners, the sum of its entries' squared sizes.
 5. mass sel ψ m: the weight ψ has on the paths of m whose tag sel picks out.
 6. isGate, isUndo: the tags of paths with both meetings, and with one.
 7. RunOK sem q x js: each number of the run js is a branch of the act q where the run has come to.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_FormsOnTheFourNumbersCornersAMeetingOfTwoNumbersAsAProgramARunFollowedWithTheHelpersMapKeptTheUndoAndTheTryThroughOneHelperWithItsTagsAndTheirMaps

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg APFSib.OneTry

namespace APFSib.TryPaths

variable {S : Type} {A : S → Type}

/-- 1. From `s`, `P` has a form whose paths, counted with repeats, are `m`. -/
def HasPaths {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {T : Type} (P : HProg sem meets T) (s : Fin 4 → S)
    (m : Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (tag : ι → T) (endS : ι → Fin 4 → S) (K : ι → Matrix W4 W4 ℂ),
    WFormAt P s ι tag endS K ∧ (Finset.univ.val.map fun p => (tag p, endS p, K p)) = m

/-- 2. The path `x` with the map `X` done first. -/
def after {T : Type} (X : Matrix W4 W4 ℂ) (x : T × (Fin 4 → S) × Matrix W4 W4 ℂ) :
    T × (Fin 4 → S) × Matrix W4 W4 ℂ :=
  (x.1, x.2.1, x.2.2 * X)

/-- 3. The paths of a run followed on the helper. -/
noncomputable def followM {T : Type} (sem : ∀ s, A s → Inst S) (q : ∀ x : S, A x)
    (finM offM : Matrix (Fin 2) (Fin 2) ℂ → (Fin 4 → S) → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) :
    List ℕ → Matrix (Fin 2) (Fin 2) ℂ → (Fin 4 → S) → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)
  | [], G, s => finM G s
  | j :: js, G, s => ∑ j' : Fin (sem (s 3) (q (s 3))).n,
      (if j'.val = j then
          followM sem q finM offM js ((sem (s 3) (q (s 3))).K j' * G)
            (Function.update s 3 ((sem (s 3) (q (s 3))).next j'))
        else offM ((sem (s 3) (q (s 3))).K j' * G)
          (Function.update s 3 ((sem (s 3) (q (s 3))).next j'))).map
        (after (onWay4 3 ((sem (s 3) (q (s 3))).K j')))

/-- 3. The paths of the reading. -/
noncomputable def readM {T : Type} (sem : ∀ s, A s → Inst S) (r : ∀ x : S, A x)
    (doneM : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ → (Fin 4 → S) →
      Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ))
    (G : Matrix (Fin 2) (Fin 2) ℂ) (s : Fin 4 → S) : Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ) :=
  ∑ k : Fin (sem (s 3) (r (s 3))).n,
    (doneM G ((sem (s 3) (r (s 3))).K k) (Function.update s 3 ((sem (s 3) (r (s 3))).next k))).map
      (after (onWay4 3 ((sem (s 3) (r (s 3))).K k)))

open Classical in
/-- 3. The paths of the undo. -/
noncomputable def undoM {T : Type} (sem : ∀ s, A s → Inst S) (q r : ∀ x : S, A x)
    (doneM : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ → (Fin 4 → S) →
      Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) :
    ℕ → Matrix (Fin 2) (Fin 2) ℂ → (Fin 4 → S) → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)
  | 0, G, s => readM sem r doneM G s
  | n + 1, G, s => if Quiet sem r (s 3) G then readM sem r doneM G s
      else ∑ j : Fin (sem (s 3) (q (s 3))).n,
        (undoM sem q r doneM n ((sem (s 3) (q (s 3))).K j * G)
          (Function.update s 3 ((sem (s 3) (q (s 3))).next j))).map
          (after (onWay4 3 ((sem (s 3) (q (s 3))).K j)))

/-- 3. The paths of the try. -/
noncomputable def tryM (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (u v : Fin 4) (q r : ∀ x : S, A x)
    (js : (Fin 4 → S) → List ℕ) (n : ℕ) (s : Fin 4 → S) :
    Multiset (TryTag × (Fin 4 → S) × Matrix W4 W4 ℂ) :=
  if meets (s u) (s 3) = true then
    ∑ r1 : Fin 2, (followM sem q
      (fun G s' => if meets (s' v) (s' 3) = true then
          ∑ r2 : Fin 2, (readM sem r
            (fun G' R s'' => {(TryTag.gate (decide (r1 = 0)) (decide (r2 = 0)) G' R, s'', 1)}) G s').map
            (after (meetK4 v 3 (decide (r2 = 0))))
        else undoM sem q r (fun G' R s'' => {(TryTag.undo (decide (r1 = 0)) G' R, s'', 1)}) n G s')
      (fun G s' => undoM sem q r (fun G' R s'' => {(TryTag.undo (decide (r1 = 0)) G' R, s'', 1)}) n G s')
      (js s) 1 s).map (after (meetK4 u 3 (decide (r1 = 0))))
  else {(TryTag.none, s, 1)}

/-- 4. The weight of a vector on the corners. -/
def wt (ψ : W4 → ℂ) : ℝ := ∑ w, Complex.normSq (ψ w)

/-- 5. The weight `ψ` has on the paths of `m` whose tag `sel` picks out. -/
noncomputable def mass {T : Type} (sel : T → Bool) (ψ : W4 → ℂ)
    (m : Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) : ℝ :=
  (m.map fun x => if sel x.1 = true then wt (x.2.2 *ᵥ ψ) else 0).sum

/-- 6. The tags of paths with both meetings. -/
def isGate : TryTag → Bool
  | .gate _ _ _ _ => true
  | _ => false

/-- 6. The tags of paths with one meeting. -/
def isUndo : TryTag → Bool
  | .undo _ _ _ => true
  | _ => false

/-- 7. Each number of the run `js` is a branch of the act `q` where the run has come to. -/
def RunOK (sem : ∀ s, A s → Inst S) (q : ∀ x : S, A x) : S → List ℕ → Prop
  | _, [] => True
  | x, j :: js => ∃ h : j < (sem x (q x)).n, RunOK sem q ((sem x (q x)).next ⟨j, h⟩) js

end APFSib.TryPaths
