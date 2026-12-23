/-
name: APFAuditor_a_joint_has_the_classes_of_the_product_exactly_when_one_reversible_change_after_it_gives_the_two_blocks_in_a_row_and_exactly_when_it_passes_after_one
title: A joint has the classes of the product exactly when one reversible change after it gives the two blocks in a row, and exactly when it passes after one
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 237, 21 December 2026, Closet auditor/237, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. runTrials, readClock: the series can be run on any ready word, and passes exactly when its table does.
 2. exactIff, matchIff: the classes in paid futures are the classes of the table; and one change matches the two runs exactly when it turns the table into the ordinary one.
 3. connect: the three are one condition.
note: So a comparison with an ordinary run on one ring is the whole test. P10 is not derived and stays counted, once. The room is the original two-ring room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AJointComparedWithTheTwoBlocksInARowOnOneRing
import Theorems.Thm_APFAuditor_every_fixed_continuation_on_the_settled_grid_acts_by_a_table_a_renaming_can_be_undone_in_every_paid_future_and_two_blocks_can_be_run_in_a_row_on_one_ring
import Definitions.Def_APFAuditor_AContinuationThatRunsAtEverySettledCutItsTableItsUndoingAndTheTwoBlocksInARow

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

theorem runTrials (p : paid C hr x w s) (r : patternOf s = rest)
    (g : acts C hr x s u F) (n : ℕ) :
    ∃ t, paid C hr x (path u w n) t ∧ t.1 = s.1 ∧ patternOf t = cut F n := by
  have steps (ms : List Signs) (v : Offer) (t : Room) (d : paid C hr x v t) (l : t.1 = s.1) :
      ∃ z, paid C hr x (ms.foldl (testWord u) v) z ∧ z.1 = s.1 ∧
        patternOf z = ms.foldl (fun a m => nextAt F m a) (patternOf t) := by
    induction ms generalizing v t with
    | nil => exact ⟨t,d,l,rfl⟩
    | cons m ms ih =>
      obtain ⟨a,b,e⟩ := prepareAgain d m
      obtain ⟨y,j,k,o⟩ := g a (b.trans l)
      obtain ⟨z,q,i,h⟩ := ih _ _ j k
      rw [o,e] at h
      exact ⟨z,q,i,h⟩
  obtain ⟨y,d,l,h⟩ := g p rfl
  obtain ⟨z,a,b,e⟩ := steps (tape.take n) _ _ d l
  rw [h,r] at e
  exact ⟨z,a,b,e⟩

theorem readClock (p : paid C hr x w s) (r : patternOf s = rest)
    (g : acts C hr x s u F) :
    fourProbeTest C hr x w s u ↔ clocked F := by
  have compareAt (i j : ℕ) :
      remaining C x (path u w i) = remaining C x (path u w j) ↔ cut F i = cut F j := by
    obtain ⟨_,d,l,h⟩ := runTrials p r g i
    obtain ⟨_,d',l',h'⟩ := runTrials p r g j
    exact ⟨fun e => h.symm.trans ((Held320.recoverPattern d d' e).trans h'),
      fun e => (Held320.samePattern d d' (l.trans l'.symm) (h.trans (e.trans h'.symm))).2.1⟩
  rw [finiteIff]
  constructor
  · rintro ⟨_,a,b⟩
    exact ⟨fun n k => (compareAt _ _).mp (a n k),fun e => b ((compareAt _ _).mpr e)⟩
  · rintro ⟨a,b⟩
    refine ⟨fun n _ => ?_,fun n k => (compareAt _ _).mpr (a n k),fun e => b ((compareAt _ _).mp e)⟩
    obtain ⟨z,d,e,_⟩ := runTrials p r g n
    exact ⟨z,d,e⟩

theorem exactIff (p : paid C hr x w s) (r : patternOf s = rest) (g : acts C hr x s u F) :
    exactPaid C x w u ↔ exactPairs F := by
  unfold exactPaid exactPairs
  simp only [equivalent p r g]

theorem matchIff (p : paid C hr x w s) (r : patternOf s = rest) (g : acts C hr x s u F)
    (A : Label) : lineMatch C x w u A ↔ (A ∘ F) = direct := by
  have e (a : Pattern) :
      remaining C x ((together w u a).append (physical A)) = remaining C x (line w a) ↔
        A (F a) = direct a := by
    obtain ⟨_,d,k,l⟩ := ends p r g a
    obtain ⟨_,m,i,j⟩ := serial p r a
    obtain ⟨_,d',k',l'⟩ := wire (C := C) (hr := hr) (x := x) (s := s) A d k
    rw [l] at l'
    exact ⟨fun v => l'.symm.trans ((Held320.recoverPattern d' m v).trans j),
      fun v => (Held320.samePattern d' m (k'.trans i.symm) (l'.trans (v.trans j.symm))).2.1⟩
  exact ⟨fun h => funext fun a => (e a).mp (h a),fun h a => (e a).mpr (congrFun h a)⟩

theorem connect (p : paid C hr x w s) (r : patternOf s = rest) (h : ready C hr x s u) :
    (exactPaid C x w u ↔ lineInterface C hr x s w u) ∧
    (exactPaid C x w u ↔ feedback C hr x s w u) := by
  obtain ⟨F,g⟩ := extract h
  have e := exactIff p r g
  have d : exactPaid C x w u ↔ feedback C hr x s w u := by
    rw [e,iffClock]
    exact exists_congr fun A => (readClock p r (compose g (wire A))).symm
  refine ⟨⟨fun k => ?_,?_⟩,d⟩
  · let A := book (row F)
    exact ⟨A,(reversible A).1,(reversible A).2,(matchIff p r g A).mpr (correct (e.mp k)).2⟩
  · rintro ⟨A,_,_,t⟩
    apply d.mpr
    refine ⟨A,(readClock p r (compose g (wire A))).mpr ?_⟩
    rw [(matchIff p r g A).mp t]
    exact loops working (by decide)

end Seeker.Audit237
