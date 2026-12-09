/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_TheWorldOfTwoCarriersAndTwoHelpersWithMeetingsOfferedOnlyWhereTwoNumbersMeetAndTheCZResourceTree
title: The world of two carriers and two helpers, with meetings offered only where two numbers meet, and the CZ
 resource tree
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 09:53 and 09:58 Pacific ("if you think about your problem for a bit it will disolve";
 "yes, proceed"), to this seat's MSG_286: the carriers only meet, and the moving falls on fresh helpers, whose
 failures are dropped and retried. The ruling of 2026-11-19: ways meet when they arrive at one place with one heading.
 The ruling of 2026-11-30 08:00: ways of different pairs that meet make the mark of the pair; any free way may stand as
 partner. The builder's pass 308: a meeting is to be had only at one place (MeetsAtOnePlace).
status: DEFINITIONS. A SUPPLIED world. Whether two numbers meet is the parameter meets, to be read from the ruling of
 2026-11-19 (one place, one heading). The helpers are ways beyond the two carriers' pairs; every instrument takes a
 free way as partner, which the parameters leave implicit.
statement:
 1. side4, onWay4, meetK4: the four numbers' corners (c, t, a, b); a map on one number's factor; the mark of the pair
    made by a meeting of two numbers.
 2. JAct4, jsem4: an instrument of the one world on any number, or a meeting of two numbers whose situations meet.
 3. helpersIn, readOut, carrierK4: the helpers at both sides; the helpers read at their last corners and forgotten;
    and the carriers' map along a leaf and a last corner of the helpers.
 4. meetCA, meetTB: the meeting of c with a, and of t with b.
 5. resTree: prep from s0; where a meets c and b meets t, the two meetings, the readings of a and of b, and the
    corrections, steered on the records and the axes read; and otherwise nothing more.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ProcessTreesOfInstrumentsOnTheCornersOfAnyFiniteSetOfNumbersTheirLeavesTheMapAlongEachWhereEachEndsAndGrafts
import Definitions.Def_APFSib_ACZResourceOnTwoHelpersEachCarrierMeetingItsHelperTheHelpersReadOnTheirAxesTheCorrectionsAndCZ
import Definitions.Def_APFSib_TheFragmentInstrumentsOnTheCarriersNumberSteeredTreesOfThemTheirEffectsAndTheSetsOfEffectsAtEachSituation

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment

namespace APFSib.ResWorld

/-- 1. The side of number `i` at a corner: 0 the first carrier c, 1 the second carrier t, 2 the helper a, 3 the
helper b. -/
def side4 (i : Fin 4) (w : W4) : Fin 2 := ![w.1.1, w.1.2, w.2.1, w.2.2] i

/-- 1. A map on one number, acting on that number's factor, the other three left as they were. -/
noncomputable def onWay4 (i : Fin 4) (K : Matrix (Fin 2) (Fin 2) ℂ) : Matrix W4 W4 ℂ :=
  Matrix.of fun x y => K (side4 i x) (side4 i y) * if ∀ k : Fin 4, k ≠ i → side4 k x = side4 k y then 1 else 0

/-- 1. The mark of the pair made by a meeting of numbers `i` and `j`, on its record `b`. -/
noncomputable def meetK4 (i j : Fin 4) (b : Bool) : Matrix W4 W4 ℂ :=
  Matrix.diagonal fun x => if decide (side4 i x = side4 j x) = b then 1 else 0

variable {S : Type} {A : S → Type}

/-- 2. What can be done: an instrument of the one world on any number at its situation, or a meeting of two numbers
whose situations meet. -/
abbrev JAct4 (A : S → Type) (meets : S → S → Bool) (s : Fin 4 → S) : Type :=
  (Σ i : Fin 4, A (s i)) ⊕ {p : Fin 4 × Fin 4 // p.1 ≠ p.2 ∧ meets (s p.1) (s p.2) = true}

/-- 2. Each act as an instrument on the four numbers. -/
noncomputable def jsem4 (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) :
    (s : Fin 4 → S) → JAct4 A meets s → InstM W4 (Fin 4 → S)
  | s, .inl a => ⟨(sem (s a.1) a.2).n, fun j => onWay4 a.1 ((sem (s a.1) a.2).K j),
      fun j => Function.update s a.1 ((sem (s a.1) a.2).next j)⟩
  | s, .inr p => ⟨2, fun k => meetK4 p.1.1 p.1.2 (decide (k = 0)), fun _ => s⟩

/-- 3. The helpers at both sides, beside the carriers. -/
noncomputable def helpersIn : Matrix W4 (Fin 2 × Fin 2) ℂ := resIn fun _ => 1 / 2

/-- 3. The helpers read at their last corners `h`, the carriers left as they were. -/
def readOut (h : Fin 2 × Fin 2) : Matrix (Fin 2 × Fin 2) W4 ℂ :=
  Matrix.of fun y w => if w.1 = y ∧ w.2 = h then 1 else 0

/-- 3. The carriers' map along a leaf and a last corner of the helpers. -/
noncomputable def carrierK4 {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {s : Fin 4 → S}
    (t : TreeM (JAct4 A meets) (jsem4 sem meets) s) (q : Fin (leafNM t) × (Fin 2 × Fin 2)) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  readOut q.2 * leafKM t q.1 * helpersIn

/-- 4. The meeting of c with a. -/
def meetCA {meets : S → S → Bool} (s : Fin 4 → S) (h : meets (s 0) (s 2) = true) : JAct4 A meets s :=
  .inr ⟨(0, 2), by decide, h⟩

/-- 4. The meeting of t with b. -/
def meetTB {meets : S → S → Bool} (s : Fin 4 → S) (h : meets (s 1) (s 3) = true) : JAct4 A meets s :=
  .inr ⟨(1, 3), by decide, h⟩

/-- 5. The CZ resource tree from `s0`. `prep` makes the resource on the helpers and walks them, dropping and
retrying where they stray. Where it ends with a meeting c and b meeting t, the two meetings (records `k1`, `k2`),
the reading of a (branch `j1`, side `rdSide _ j1`, axis `axis` there), the reading of b (branch `j2`), and the
corrections `corr`, steered on the records, the sides and the axes. Otherwise nothing more is done. -/
noncomputable def resTree (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (prep : ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (rd : ∀ x : S, A x) (rdSide : ∀ x : S, Fin (sem x (rd x)).n → Bool) (axis : S → ℂ)
    (corr : Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (s0 : Fin 4 → S) : TreeM (JAct4 A meets) (jsem4 sem meets) s0 :=
  graftM (prep s0) (fun s1 =>
    if h : meets (s1 0) (s1 2) = true ∧ meets (s1 1) (s1 3) = true then
      .step s1 (meetCA s1 h.1) (fun (k1 : Fin 2) =>
        .step s1 (meetTB s1 h.2) (fun (k2 : Fin 2) =>
          .step s1 (.inl ⟨2, rd (s1 2)⟩) (fun j1 =>
            .step (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1))
              (.inl ⟨3, rd (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3)⟩) (fun j2 =>
              corr (decide (k1 = 0)) (decide (k2 = 0)) (rdSide (s1 2) j1)
                (rdSide (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3) j2) (axis (s1 2))
                (axis (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3)) _))))
    else .done s1)

end APFSib.ResWorld
