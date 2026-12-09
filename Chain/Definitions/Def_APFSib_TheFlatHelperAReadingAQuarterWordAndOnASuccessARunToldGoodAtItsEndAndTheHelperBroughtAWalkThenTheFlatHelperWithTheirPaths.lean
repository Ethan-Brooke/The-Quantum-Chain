/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_TheFlatHelperAReadingAQuarterWordAndOnASuccessARunToldGoodAtItsEndAndTheHelperBroughtAWalkThenTheFlatHelperWithTheirPaths
title: The flat helper: a reading, a quarter word, and on a success a run, told good at its end; and the helper
 brought: a walk, then the flat helper; with their paths
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 07:44 Pacific: "Proceed". Rows 221 and 223 (followP, readP, followM, readM, after).
status: DEFINITIONS. Number 3 is the helper.
statement:
 1. flat2P q isSucc js1: the act q on the helper; on a branch isSucc picks out, the run js1 chooses where that
    branch ends, the end told good if the run is followed and not good if it is left; on any other branch, not good.
 2. flatP q r isSucc js1: the act r on the helper, then flat2P.
 3. bringP W q r isSucc js1: the walk W chooses at the start; where it is told good, flatP; elsewhere not good.
 4. flat2M, flatM, bringM: their paths, built by the same steps; bringM from the walk's paths.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheTrysPathsAsAListWithRepeatsBuiltByTheProgramsOwnStepsAndTheWeightAVectorHasOnThePathsOfOneKind

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg APFSib.OneTry
  APFSib.TryPaths

namespace APFSib.FlatHelper

variable {S : Type} {A : S → Type}

/-- 1. The act `q` on the helper; on a branch `isSucc` picks out, the run `js1` chooses where that branch ends, the
end told good if the run is followed and not good if it is left; on any other branch, not good. -/
noncomputable def flat2P (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (q : ∀ x : S, A x)
    (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ) : HProg sem meets Bool :=
  hact 3 (fun s => q (s 3)) (fun s j =>
    if isSucc (s 3) j = true then
      (fun k s' => followP q (fun _ => hret true) (fun _ => hret false) (js1 s') 1 k s')
    else hret false)

/-- 2. The act `r` on the helper, then `flat2P`. -/
noncomputable def flatP (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (q r : ∀ x : S, A x)
    (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ) : HProg sem meets Bool :=
  readP r (fun _ _ => flat2P sem meets q isSucc js1) 1

/-- 3. The walk `W` chooses at the start; where it is told good, `flatP`; elsewhere not good. -/
noncomputable def bringP (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (W : (Fin 4 → S) → HProg sem meets Bool)
    (q r : ∀ x : S, A x) (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ) :
    HProg sem meets Bool :=
  fun k s => hbind (W s) (fun ok => if ok = true then flatP sem meets q r isSucc js1 else hret false) k s

/-- 4. The paths of `flat2P`. -/
noncomputable def flat2M (sem : ∀ s, A s → Inst S) (q : ∀ x : S, A x)
    (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ) (s : Fin 4 → S) :
    Multiset (Bool × (Fin 4 → S) × Matrix W4 W4 ℂ) :=
  ∑ j : Fin (sem (s 3) (q (s 3))).n,
    (if isSucc (s 3) j = true then
        followM sem q (fun _ s'' => {(true, s'', 1)}) (fun _ s'' => {(false, s'', 1)})
          (js1 (Function.update s 3 ((sem (s 3) (q (s 3))).next j))) 1
          (Function.update s 3 ((sem (s 3) (q (s 3))).next j))
      else {(false, Function.update s 3 ((sem (s 3) (q (s 3))).next j), 1)}).map
      (after (onWay4 3 ((sem (s 3) (q (s 3))).K j)))

/-- 4. The paths of `flatP`. -/
noncomputable def flatM (sem : ∀ s, A s → Inst S) (q r : ∀ x : S, A x)
    (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ) (s : Fin 4 → S) :
    Multiset (Bool × (Fin 4 → S) × Matrix W4 W4 ℂ) :=
  readM sem r (fun _ _ s' => flat2M sem q isSucc js1 s') 1 s

/-- 4. The paths of `bringP`, from the walk's paths. -/
noncomputable def bringM (sem : ∀ s, A s → Inst S) (q r : ∀ x : S, A x)
    (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ)
    (mW : Multiset (Bool × (Fin 4 → S) × Matrix W4 W4 ℂ)) : Multiset (Bool × (Fin 4 → S) × Matrix W4 W4 ℂ) :=
  mW.bind fun x => (if x.1 = true then flatM sem q r isSucc js1 x.2.1 else {(false, x.2.1, 1)}).map (after x.2.2)

end APFSib.FlatHelper
