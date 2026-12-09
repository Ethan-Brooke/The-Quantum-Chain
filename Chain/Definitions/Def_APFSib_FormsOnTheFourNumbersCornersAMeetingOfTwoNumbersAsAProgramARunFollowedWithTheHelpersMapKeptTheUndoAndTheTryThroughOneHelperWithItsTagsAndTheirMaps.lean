/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_FormsOnTheFourNumbersCornersAMeetingOfTwoNumbersAsAProgramARunFollowedWithTheHelpersMapKeptTheUndoAndTheTryThroughOneHelperWithItsTagsAndTheirMaps
title: Forms on the four numbers' corners; a meeting of two numbers as a program; a run followed with the helper's
 map kept; the undo; and the try through one helper, with its tags and their maps
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 07:01 Pacific: "Proceed", to this seat's line "Next I build the try as a tree: a flat
 helper brought to a number, the two meetings, the run, the reading and the undo, then its form and weight."
 Row 185's world of four numbers (JAct4, jsem4, onWay4, meetK4); row 203's helper programs (HProg, hret, hact,
 hbind, PFormAt).
status: DEFINITIONS. Number 3 is the helper.
statement:
 1. WFormAt P s ι tag endS K: from s, the leaves of P are, path by path, those of what is set at the path's end
    with its tag, after the map K p on the four numbers' corners. It is row 203's PFormAt with any map on the
    corners in place of 1 ⊗ K, and with sums into any commutative monoid.
 2. HasForm P s good: P has such a form from s, every path's tag, end and map being good.
 3. hmeetAt i j hij cont els: where numbers i and j meet, their meeting, then cont for its record; elsewhere els.
 4. followP q fin off js G: the act q on the helper again and again; while its branches are the run js, on; at
    the run's end fin, and off the run off, each told the product of the branch maps so far after G.
 5. Quiet sem r x G: each branch map of the act r at x, after G, has rows of one size.
 6. readP r done G: the act r on the helper, then done told G and the branch map.
 7. undoP q r done n G: where the reading at the helper's place is quiet after G, the reading; elsewhere the act q
    and the same again, n times at most, and then the reading.
 8. TryTag: nothing done; or both meetings, with their records, the helper's map between them and the reading's
    branch map; or one meeting, with its record, the helper's map after it and the reading's branch map.
 9. pathMap u v t: the map on the corners that a path told t has applied.
 10. runEnd, runMap: where a run of the act q ends, and the product of its branch maps.
 11. TagOf: what a path's tag is known to hold: on both meetings, the map between is the run's and the reading is
    at the run's end; on one meeting, the reading's map is a branch map of r somewhere.
 12. tryP: where u meets the helper, their meeting; the run js; at its end, where v meets the helper, their
    meeting and the reading; off the run, or where v does not meet the helper, the undo.
note: The program keeps the helper's map so that its tags can tell it. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Definitions.Def_APFSib_HelperProgramsTreesOnTheHelpersWithAContinuationAtEachEndToldATagTheirActsMeetingsAndBindsAndTheirFormAtASituation

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg

namespace APFSib.OneTry

variable {S : Type} {A : S → Type}

/-- 1. From `s`, the leaves of `P` are, path by path, those of what is set at the path's end with its tag, after
the map `K p` on the four numbers' corners. -/
def WFormAt {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {T : Type} (P : HProg sem meets T) (s : Fin 4 → S)
    (ι : Type) [Fintype ι] (tag : ι → T) (endS : ι → Fin 4 → S) (K : ι → Matrix W4 W4 ℂ) : Prop :=
  (∀ (k : T → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s) (M : Type) [AddCommMonoid M]
      (Φ : Matrix W4 W4 ℂ → M),
    ∑ l, Φ (leafKM (P k s) l) =
      ∑ p, ∑ l' : Fin (leafNM (k (tag p) (endS p))), Φ (leafKM (k (tag p) (endS p)) l' * K p)) ∧
  (∀ (k : T → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s) (l : Fin (leafNM (P k s))),
    ∃ (p : ι) (l' : Fin (leafNM (k (tag p) (endS p)))),
      leafKM (P k s) l = leafKM (k (tag p) (endS p)) l' * K p ∧
      leafEndM (P k s) l = leafEndM (k (tag p) (endS p)) l')

/-- 2. `P` has a form from `s`, every path's tag, end and map being good. -/
def HasForm {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {T : Type} (P : HProg sem meets T) (s : Fin 4 → S)
    (good : T → (Fin 4 → S) → Matrix W4 W4 ℂ → Prop) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (tag : ι → T) (endS : ι → Fin 4 → S) (K : ι → Matrix W4 W4 ℂ),
    WFormAt P s ι tag endS K ∧ ∀ p, good (tag p) (endS p) (K p)

/-- 3. Where numbers `i` and `j` meet, their meeting, then `cont` for its record; elsewhere `els`. -/
noncomputable def hmeetAt {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {T : Type} (i j : Fin 4) (hij : i ≠ j)
    (cont : (Fin 4 → S) → Fin 2 → HProg sem meets T) (els : HProg sem meets T) : HProg sem meets T :=
  fun k s => if h : meets (s i) (s j) = true then
      .step s (.inr ⟨(i, j), hij, h⟩) (fun r => cont s r k _)
    else els k s

/-- 4. The act `q` on the helper again and again: while its branches are the run `js`, on; at the run's end `fin`,
and off the run `off`, each told the product of the branch maps so far after `G`. -/
noncomputable def followP {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {T : Type} (q : ∀ x : S, A x)
    (fin off : Matrix (Fin 2) (Fin 2) ℂ → HProg sem meets T) :
    List ℕ → Matrix (Fin 2) (Fin 2) ℂ → HProg sem meets T
  | [], G => fin G
  | j :: js, G => hact 3 (fun s => q (s 3))
      (fun s j' => if j'.val = j then followP q fin off js ((sem (s 3) (q (s 3))).K j' * G)
        else off ((sem (s 3) (q (s 3))).K j' * G))

/-- 5. Each branch map of the act `r` at `x`, after `G`, has rows of one size. -/
def Quiet (sem : ∀ s, A s → Inst S) (r : ∀ x : S, A x) (x : S) (G : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ (k : Fin (sem x (r x)).n) (a : Fin 2), ‖((sem x (r x)).K k * G) a 1‖ = ‖((sem x (r x)).K k * G) a 0‖

/-- 6. The act `r` on the helper, then `done` told `G` and the branch map. -/
noncomputable def readP {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {T : Type} (r : ∀ x : S, A x)
    (done : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ → HProg sem meets T)
    (G : Matrix (Fin 2) (Fin 2) ℂ) : HProg sem meets T :=
  hact 3 (fun s => r (s 3)) (fun s k => done G ((sem (s 3) (r (s 3))).K k))

open Classical in
/-- 7. Where the reading at the helper's place is quiet after `G`, the reading; elsewhere the act `q` and the same
again, `n` times at most, and then the reading. -/
noncomputable def undoP {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {T : Type} (q r : ∀ x : S, A x)
    (done : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ → HProg sem meets T) :
    ℕ → Matrix (Fin 2) (Fin 2) ℂ → HProg sem meets T
  | 0, G => readP r done G
  | n + 1, G => fun k s => if Quiet sem r (s 3) G then readP r done G k s
      else hact 3 (fun s => q (s 3)) (fun s j => undoP q r done n ((sem (s 3) (q (s 3))).K j * G)) k s

/-- 8. What the end of a try is told. -/
inductive TryTag : Type where
  | none : TryTag
  | gate (r1 r2 : Bool) (G R : Matrix (Fin 2) (Fin 2) ℂ) : TryTag
  | undo (r1 : Bool) (G R : Matrix (Fin 2) (Fin 2) ℂ) : TryTag

/-- 9. The map on the corners that a path told `t` has applied. -/
noncomputable def pathMap (u v : Fin 4) : TryTag → Matrix W4 W4 ℂ
  | .none => 1
  | .gate r1 r2 G R => onWay4 3 R * meetK4 v 3 r2 * onWay4 3 G * meetK4 u 3 r1
  | .undo r1 G R => onWay4 3 R * onWay4 3 G * meetK4 u 3 r1

/-- 10. Where a run of the act `q` ends. A branch number past the act's branches ends the run. -/
noncomputable def runEnd (sem : ∀ s, A s → Inst S) (q : ∀ x : S, A x) : S → List ℕ → S
  | x, [] => x
  | x, j :: js => if h : j < (sem x (q x)).n then runEnd sem q ((sem x (q x)).next ⟨j, h⟩) js else x

/-- 10. The product of a run's branch maps, the first rightmost. -/
noncomputable def runMap (sem : ∀ s, A s → Inst S) (q : ∀ x : S, A x) : S → List ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | _, [] => 1
  | x, j :: js => if h : j < (sem x (q x)).n then
      runMap sem q ((sem x (q x)).next ⟨j, h⟩) js * (sem x (q x)).K ⟨j, h⟩ else 1

/-- 11. What a path's tag is known to hold, the helper having started at `x0` with the run `js` to follow. -/
def TagOf (sem : ∀ s, A s → Inst S) (q r : ∀ x : S, A x) (x0 : S) (js : List ℕ) : TryTag → Prop
  | .none => True
  | .gate _ _ G R => G = runMap sem q x0 js ∧
      ∃ (x : S) (k : Fin (sem x (r x)).n), x = runEnd sem q x0 js ∧ R = (sem x (r x)).K k
  | .undo _ _ R => ∃ (x : S) (k : Fin (sem x (r x)).n), R = (sem x (r x)).K k

/-- 12. The try. Where `u` meets the helper, their meeting; the run `js`; at its end, where `v` meets the helper,
their meeting and the reading; off the run, or where `v` does not meet the helper, the undo. -/
noncomputable def tryP (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (u v : Fin 4) (hu : u ≠ 3) (hv : v ≠ 3)
    (q r : ∀ x : S, A x) (js : (Fin 4 → S) → List ℕ) (n : ℕ) : HProg sem meets TryTag :=
  hmeetAt u 3 hu
    (fun s r1 => followP q
      (fun G => hmeetAt v 3 hv
        (fun _ r2 => readP r (fun G' R => hret (.gate (decide (r1 = 0)) (decide (r2 = 0)) G' R)) G)
        (undoP q r (fun G' R => hret (.undo (decide (r1 = 0)) G' R)) n G))
      (fun G => undoP q r (fun G' R => hret (.undo (decide (r1 = 0)) G' R)) n G)
      (js s) 1)
    (hret .none)

end APFSib.OneTry
