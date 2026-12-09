/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_TheMeetingHeldTheParityQuarterTurnOnTwoNumbersCornersAndTheWorldOfTwoCarriersAndTwoHelpersWhoseMeetingsAreHeldOrRead
title: The meeting held: the parity quarter turn on two numbers' corners; and the world of two carriers and two helpers
 whose meetings are held or read
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 16:53 Pacific: "proceed as advised" (RULING of 16:54: when two ways meet, the meeting
 is a hold of their joint, the parity quarter turn; the mark of the pair is made only when a meeting is read; and the
 reading of 2026-11-20 of a hold includes the identity rearrangement). This seat's TEE_UP of 16:50. This seat's world
 of two carriers and two helpers (APFSib.ResWorld, row 185) and its joint's carriers' maps and processes
 (APFSib.ResJoint, row 187), whose old files stay as filed.
status: DEFINITIONS. A SUPPLIED world: row 185's, with a meeting also to be held.
statement:
 1. qturn2: on two numbers' corners, the parity quarter turn: the corners where the two are on opposite sides are
    turned a quarter turn (times i) against those where they are on the same side.
 2. sQ: on one number, its far side turned a quarter turn.
 3. meetHold4: the parity quarter turn of numbers i and j among the four, the other two left as they were.
 4. holdCorner, readThree: the hold on a corner carrying its phase, and the three readings of two numbers (the first's
    side, the second's side, and the mark of the pair), for the typed definition of a hold.
 5. JAct4H, jsem4H: what can be done in the world whose meetings are held or read: an act of row 185's world (an
    instrument of the one world on a number, or a meeting read, making the mark of the pair), or a meeting held.
 6. carrierKH, resProcsH: the carriers' maps in row and the processes of this world, as row 187's are of row 185's.
 7. holdCT: the tree that holds the meeting of the two carriers where they meet.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheJointOfTheTwoCarriersInTheWorldOfTwoCarriersAndTwoHelpersItsCarriersMapsInRowAFamilyOfMapsActingOnMixturesOfJointsAndItsProcesses
import Definitions.Def_APFPaper5_K2_Hold

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.ResJoint APFSib.JointBridge

namespace APFSib.HoldWorld

/-- 1. The parity quarter turn on two numbers' corners: the corners where the two are on opposite sides are turned
a quarter turn against those where they are on the same side. -/
noncomputable def qturn2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal fun ab => if ab.1 = ab.2 then 1 else Complex.I

/-- 2. One number's far side turned a quarter turn. -/
noncomputable def sQ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun a => if a = 0 then 1 else Complex.I

/-- 3. The parity quarter turn of numbers `i` and `j` among the four, the other two left as they were. -/
noncomputable def meetHold4 (i j : Fin 4) : Matrix W4 W4 ℂ :=
  Matrix.diagonal fun x => if side4 i x = side4 j x then 1 else Complex.I

/-- 4. The hold on a corner of two numbers carrying its phase: the corner stays, and its phase is turned a quarter
turn where the two are on opposite sides. -/
noncomputable def holdCorner (p : (Fin 2 × Fin 2) × ℂ) : (Fin 2 × Fin 2) × ℂ :=
  (p.1, (if p.1.1 = p.1.2 then 1 else Complex.I) * p.2)

/-- 4. The three readings of two numbers at a corner: the first's side, the second's side, and the mark of the pair
(whether the two are on the same side). -/
def readThree (i : Fin 3) (p : (Fin 2 × Fin 2) × ℂ) : Bool :=
  ![decide (p.1.1 = 1), decide (p.1.2 = 1), decide (p.1.1 = p.1.2)] i

variable {S : Type} {A : S → Type}

/-- 5. What can be done in the world whose meetings are held or read: an act of row 185's world, or a meeting of
two numbers whose situations meet, held. -/
abbrev JAct4H (A : S → Type) (meets : S → S → Bool) (s : Fin 4 → S) : Type :=
  JAct4 A meets s ⊕ {p : Fin 4 × Fin 4 // p.1 ≠ p.2 ∧ meets (s p.1) (s p.2) = true}

/-- 5. Each act as an instrument on the four numbers: row 185's acts as there; a meeting held as the parity quarter
turn, one branch, the situations left as they were. -/
noncomputable def jsem4H (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) :
    (s : Fin 4 → S) → JAct4H A meets s → InstM W4 (Fin 4 → S)
  | s, .inl a => jsem4 sem meets s a
  | s, .inr p => ⟨1, fun _ => meetHold4 p.1.1 p.1.2, fun _ => s⟩

/-- 6. The carriers' maps of a tree of this world, one for each leaf and each last corner of the helpers, in row:
the helpers at both sides, the tree run, the helpers read at their last corners and forgotten. -/
noncomputable def carrierKH {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {s : Fin 4 → S}
    (t : TreeM (JAct4H A meets) (jsem4H sem meets) s) (q : Fin (leafNM t * 4)) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  readOut (corners.symm (finProdFinEquiv.symm q).2) * leafKM t (finProdFinEquiv.symm q).1 * helpersIn

/-- 6. The processes of the two carriers' joint in this world, measured at the carriers' situations at `s0`: the
trees from `s0`, each acting joint by joint through its carriers' maps. -/
noncomputable def resProcsH (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (s0 : Fin 4 → S) :
    APFTarget.Processes (APFSib.TwoPairs.pairFragment A sem (s0 0) A sem (s0 1)) where
  Pr := TreeM (JAct4H A meets) (jsem4H sem meets) s0
  act := fun t σ => kmixAct (carrierKH t) σ

/-- 7. The tree that holds the meeting of the two carriers, where they meet. -/
noncomputable def holdCT (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (s : Fin 4 → S)
    (h : meets (s 0) (s 1) = true) : TreeM (JAct4H A meets) (jsem4H sem meets) s :=
  .step s (.inr ⟨(0, 1), by decide, h⟩) (fun _ => .done s)

end APFSib.HoldWorld
