/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_TheHelperBroughtWithAGoodEndToldTheHelpersMapSinceBeforeTheReadingWithItsPathsAndAPathWithItsTagChanged
title: The helper brought, with a good end told the helper's map since before the reading; with its paths; and a
 path with its tag changed
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 10:01 Pacific: "proceed", to this seat's line on the builder's row 236 and the
 bringing that tells the helper's map. Row 227's Def (flat2P, flatP, bringP and their paths), which these follow
 step for step; rows 221 and 223 (followP, readP, followM, readM, after).
status: DEFINITIONS.
statement: in words.
 1. (retag) A path with its tag changed by a map of tags; its end and its map are kept.
 2. (flat2T) As flat2P, after a reading whose branch map was R0: the act q on the helper; on a branch isSucc picks
    out, the run js1 chooses; an end where the run is followed is told the product of the branch maps of the run,
    of that branch and R0; any other end is told nothing.
 3. (flatT) The act r on the helper, then flat2T with that act's branch map.
 4. (bringT) The walk W chooses at the start; where it is told good, flatT; elsewhere the end is told nothing.
 5. (flat2TM, flatTM, bringTM) Their paths.
note: Nothing here says what q, r, isSucc, js1 or W are. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFSib_TheFlatHelperAReadingAQuarterWordAndOnASuccessARunToldGoodAtItsEndAndTheHelperBroughtAWalkThenTheFlatHelperWithTheirPaths

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg APFSib.OneTry
  APFSib.TryPaths APFSib.FlatHelper

namespace APFSib.TellBring

variable {S : Type} {A : S → Type}

/-- 1. A path with its tag changed by `g`. -/
def retag {T T' : Type} (g : T → T') (x : T × (Fin 4 → S) × Matrix W4 W4 ℂ) :
    T' × (Fin 4 → S) × Matrix W4 W4 ℂ :=
  (g x.1, x.2.1, x.2.2)

/-- 2. As `flat2P`, after a reading whose branch map was `R0`; a good end is told the helper's map since before
that reading. -/
noncomputable def flat2T (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (q : ∀ x : S, A x)
    (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ)
    (R0 : Matrix (Fin 2) (Fin 2) ℂ) : HProg sem meets (Option (Matrix (Fin 2) (Fin 2) ℂ)) :=
  hact 3 (fun s => q (s 3)) (fun s j =>
    if isSucc (s 3) j = true then
      (fun k s' => followP q (fun G => hret (some G)) (fun _ => hret none) (js1 s')
        ((sem (s 3) (q (s 3))).K j * R0) k s')
    else hret none)

/-- 3. The act `r` on the helper, then `flat2T` with its branch map. -/
noncomputable def flatT (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (q r : ∀ x : S, A x)
    (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ) :
    HProg sem meets (Option (Matrix (Fin 2) (Fin 2) ℂ)) :=
  readP r (fun _ R0 => flat2T sem meets q isSucc js1 R0) 1

/-- 4. The walk `W` chooses at the start; where it is told good, `flatT`; elsewhere the end is told nothing. -/
noncomputable def bringT (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (W : (Fin 4 → S) → HProg sem meets Bool)
    (q r : ∀ x : S, A x) (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ) :
    HProg sem meets (Option (Matrix (Fin 2) (Fin 2) ℂ)) :=
  fun k s => hbind (W s) (fun ok => if ok = true then flatT sem meets q r isSucc js1 else hret none) k s

/-- 5. The paths of `flat2T`. -/
noncomputable def flat2TM (sem : ∀ s, A s → Inst S) (q : ∀ x : S, A x)
    (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ)
    (R0 : Matrix (Fin 2) (Fin 2) ℂ) (s : Fin 4 → S) :
    Multiset (Option (Matrix (Fin 2) (Fin 2) ℂ) × (Fin 4 → S) × Matrix W4 W4 ℂ) :=
  ∑ j : Fin (sem (s 3) (q (s 3))).n,
    (if isSucc (s 3) j = true then
        followM sem q (fun G s'' => {(some G, s'', 1)}) (fun _ s'' => {(none, s'', 1)})
          (js1 (Function.update s 3 ((sem (s 3) (q (s 3))).next j))) ((sem (s 3) (q (s 3))).K j * R0)
          (Function.update s 3 ((sem (s 3) (q (s 3))).next j))
      else {(none, Function.update s 3 ((sem (s 3) (q (s 3))).next j), 1)}).map
      (after (onWay4 3 ((sem (s 3) (q (s 3))).K j)))

/-- 5. The paths of `flatT`. -/
noncomputable def flatTM (sem : ∀ s, A s → Inst S) (q r : ∀ x : S, A x)
    (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ) (s : Fin 4 → S) :
    Multiset (Option (Matrix (Fin 2) (Fin 2) ℂ) × (Fin 4 → S) × Matrix W4 W4 ℂ) :=
  readM sem r (fun _ R0 s' => flat2TM sem q isSucc js1 R0 s') 1 s

/-- 5. The paths of `bringT`, from the walk's paths. -/
noncomputable def bringTM (sem : ∀ s, A s → Inst S) (q r : ∀ x : S, A x)
    (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ)
    (mW : Multiset (Bool × (Fin 4 → S) × Matrix W4 W4 ℂ)) :
    Multiset (Option (Matrix (Fin 2) (Fin 2) ℂ) × (Fin 4 → S) × Matrix W4 W4 ℂ) :=
  mW.bind fun x => (if x.1 = true then flatTM sem q r isSucc js1 x.2.1 else {(none, x.2.1, 1)}).map (after x.2.2)

end APFSib.TellBring
