/-
name: APFAuditor_a_joint_has_the_classes_of_the_product_exactly_when_one_fixed_paid_word_leads_from_it_to_the_two_blocks_in_a_row_and_one_leads_back
title: A joint has the classes of the product exactly when one fixed paid word leads from it to the two blocks in a row, and one leads back
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 237, 21 December 2026, Closet auditor/237, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. lineClasses: the two blocks in a row have the classes of the product.
 2. eachDirection, twoDirections: a word forward says that the joint keeps enough, a word back that it keeps no more, and together they are the classes.
 3. examples: a joint that keeps one more bit fails only the way back, a blank one fails only the way forward, and the mirrored one fails both.
note: That both words exist for a given joint is a premise about it. P10 is not derived and stays counted, once. The room is the original two-ring room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AWordFromTheJointToTheTwoBlocksInARowAndAWordBack
import Theorems.Thm_APFAuditor_a_joint_has_the_classes_of_the_product_exactly_when_one_reversible_change_after_it_gives_the_two_blocks_in_a_row_and_exactly_when_it_passes_after_one
import Definitions.Def_APFAuditor_AJointComparedWithTheTwoBlocksInARowOnOneRing

set_option autoImplicit false

namespace Seeker.Audit237

open Seeker.Cancel321

open Seeker.Effects321 Seeker.Duty321

open Seeker.Trial320

open Seeker.Other319 (mirror lead)

open Seeker.Serial319 (fine doubleRoom doubleWord)

open Seeker.Pack320 Seeker.Meet317

open Seeker.Close318

open APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316

open Seeker.Reuse116 (remaining)

open Seeker.Families090 (cellTest90)

open Astra.RecordRefinement316 Astra.Apparatus316

open APFSib.JointSheets

open Seeker.Frame194 (swapCtx exchangeRoom)

variable {t : Room} {v : Offer}

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)

open APFOne.OccupiedFlight (charge charge_append)

open APFOccupant.AnyRings APFOccupant.RingWords

open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)

open Seeker.Pair083 (named83)

open Seeker.Return (cls satisfies)

open Seeker.Price086 (bill86)

variable {y : Room}

open Whole335 Cycle326 Contact326

open Audit236

variable {u : Offer} {F : Receiver}

theorem lineClasses (p : paid C hr x w s) (r : patternOf s = rest) (a d : Pattern) :
    remaining C x (line w a) = remaining C x (line w d) ↔
    productReading (array a) = productReading (array d) := by
  obtain ⟨_,k,i,h⟩ := serial p r a
  obtain ⟨_,l,j,u⟩ := serial p r d
  rw [← viaPhase]
  exact ⟨fun e => congrArg Prod.snd (h.symm.trans ((Held320.recoverPattern k l e).trans u)),
    fun e => (Held320.samePattern k l (i.trans j.symm)
      (h.trans ((congrArg (fun z => (base,z)) e).trans u.symm))).2.1⟩

/-- The forward obligation makes a receiver sufficient. Only the
    opposite obligation bounds what else can survive there. -/
theorem eachDirection (p : paid C hr x w s) (r : patternOf s = rest)
    (g : acts C hr x s u F) :
    (presents C hr x s w u ↔ ∀ a b, F a = F b → phase a = phase b) ∧
    (returns C hr x s w u ↔ ∀ a b, phase a = phase b → F a = F b) := by
  constructor
  · constructor
    · rintro ⟨d,k⟩ a b e
      have h := common_suffix ((equivalent p r g a b).mpr e) d
      rw [(k a).2,(k b).2] at h
      exact (viaPhase a b).mpr ((lineClasses p r a b).mp h)
    · intro h
      classical
      have chooseD (z : Pattern) : ∃ y, ∀ a, F a = z → direct a = y := by
        by_cases e : ∃ a, F a = z
        · obtain ⟨a,rfl⟩ := e
          exact ⟨direct a,fun b j => congrArg (fun k => (base,k)) (h b a j)⟩
        · exact ⟨rest,fun a j => (e ⟨a,j⟩).elim⟩
      let D : Receiver := fun z => (chooseD z).choose
      refine ⟨physical D,fun a => ?_⟩
      obtain ⟨_,j,l,i⟩ := ends p r g a
      obtain ⟨t,k,n,m⟩ := wire (C := C) (hr := hr) (x := x) (s := s) D j l
      obtain ⟨_,d,o,q⟩ := serial p r a
      have hD : direct a = D (F a) := (chooseD _).choose_spec a rfl
      rw [i,← hD] at m
      exact ⟨⟨t,k,n⟩,(Held320.samePattern k d (n.trans o.symm) (m.trans q.symm)).2.1⟩
  · constructor
    · rintro ⟨d,k⟩ a b e
      have h := common_suffix ((lineClasses p r a b).mpr ((viaPhase a b).mp e)) d
      rw [(k a).2,(k b).2] at h
      exact (equivalent p r g a b).mp h
    · intro h
      refine ⟨u,fun a => ?_⟩
      obtain ⟨_,j,l,i⟩ := serial p r a
      obtain ⟨t,k,n,m⟩ := g j l
      obtain ⟨_,d,o,q⟩ := ends p r g a
      have e : F (direct a) = F a := h _ _ (rightRow _)
      rw [i,e] at m
      exact ⟨⟨t,k,n⟩,(Held320.samePattern k d (n.trans o.symm) (m.trans q.symm)).2.1⟩

theorem twoDirections (p : paid C hr x w s) (r : patternOf s = rest)
    (h : ready C hr x s u) :
    exactPaid C x w u ↔ presents C hr x s w u ∧ returns C hr x s w u := by
  obtain ⟨F,g⟩ := extract h
  rw [exactIff p r g,(eachDirection p r g).1,(eachDirection p r g).2]
  exact ⟨fun k => ⟨fun a b e => (viaPhase a b).mpr ((k a b).mp e),
    fun a b e => (k a b).mpr ((viaPhase a b).mp e)⟩,fun ⟨l,m⟩ a b =>
      (show F a = F b ↔ phase a = phase b from ⟨l a b,m a b⟩).trans (viaPhase a b)⟩

theorem examples (p : paid C hr x w s) (r : patternOf s = rest) :
    (presents C hr x s w (physical extraBit) ∧ ¬ returns C hr x s w (physical extraBit)) ∧
    (¬ presents C hr x s w (physical blank) ∧ returns C hr x s w (physical blank)) ∧
    (¬ presents C hr x s w (physical opposite) ∧ ¬ returns C hr x s w (physical opposite)) := by
  rw [(eachDirection p r (wire extraBit)).1,(eachDirection p r (wire extraBit)).2,
    (eachDirection p r (wire blank)).1,(eachDirection p r (wire blank)).2,
    (eachDirection p r (wire opposite)).1,(eachDirection p r (wire opposite)).2]
  exact ⟨⟨fun _ _ e => congrArg Prod.snd e,fun h =>
    (by decide : extraBit (Cycle326.one,base) ≠ extraBit (base,Cycle326.one))
      (h _ _ (by decide))⟩,⟨fun h =>
    (by decide : phase rest ≠ phase (base,Cycle326.one)) (h _ _ rfl),
    fun _ _ _ => rfl⟩,⟨fun h =>
    (by decide : phase rest ≠ phase (Cycle326.one,Cycle326.one)) (h _ _ (by decide)),
    fun h => (by decide : opposite (Cycle326.one,base) ≠ opposite (base,Cycle326.one))
      (h _ _ (by decide))⟩⟩

end Seeker.Audit237
