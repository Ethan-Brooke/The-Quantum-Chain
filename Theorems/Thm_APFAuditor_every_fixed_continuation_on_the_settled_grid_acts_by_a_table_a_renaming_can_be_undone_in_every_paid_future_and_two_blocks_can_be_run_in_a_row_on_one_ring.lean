/-
name: APFAuditor_every_fixed_continuation_on_the_settled_grid_acts_by_a_table_a_renaming_can_be_undone_in_every_paid_future_and_two_blocks_can_be_run_in_a_row_on_one_ring
title: Every fixed continuation on the settled grid acts by a table, a renaming can be undone in every paid future, and two blocks can be run in a row on one ring
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 237, 21 December 2026, Closet auditor/237, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. extract, wire, compose: a word that always runs over the grid acts by a table, and tables compose.
 2. turnBack, reversible: a renaming and its reverse leave every paid future as it was.
 3. serial, ends, equivalent: the knocks of both members given in a row to one ring end at the sum; and after a joint two inputs have the same paid futures exactly when its table does not tell them.
note: Undoing is said of paid futures. No undoing of raw words or of a hold is claimed. P10 is not derived and stays counted, once. The room is the original two-ring room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AContinuationThatRunsAtEverySettledCutItsTableItsUndoingAndTheTwoBlocksInARow
import Theorems.Thm_APFAuditor_two_inputs_with_one_product_are_two_with_one_sum_and_any_finite_part_of_a_faithful_row_can_be_renamed_to_the_second_ring_alone
import Theorems.Thm_APFAuditor_a_receiver_has_the_classes_of_the_product_exactly_when_after_one_reversible_renaming_set_on_four_answers_it_passes_the_one_series
import Definitions.Def_APFAuditor_AReversibleRenamingOfSettingsTheRowWithTheFirstAtRestAndExactClasses
import Definitions.Def_APFAuditor_TheRenamingSetFromTheFourAnswersOnTheRowWithTheFirstAtRest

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

open Actual335

variable {u d : Offer} {F G : Receiver}

theorem extract (h : ready C hr x s u) : ∃ F, acts C hr x s u F := by
  obtain ⟨F,k⟩ := recoverMap C hr x s u
  refine ⟨F,?_⟩
  intro v t a e
  obtain ⟨y,p,r⟩ := h a e
  exact ⟨y,p,r,(k _ _ ⟨v,t,y,a,e,rfl,p,r,rfl⟩).symm⟩

theorem wire (F : Receiver) : acts C hr x s (physical F) F := by
  intro v t a e
  obtain ⟨j,g,k⟩ := Wire336.run a F
  exact ⟨_,j,g.trans e,k⟩

theorem compose (f : acts C hr x s u F) (g : acts C hr x s d G) :
    acts C hr x s (u.append d) (G ∘ F) := by
  intro v t a e
  obtain ⟨y,i,l,j⟩ := f a e
  obtain ⟨z,o,n,m⟩ := g i l
  rw [← Word.append_assoc]
  exact ⟨z,o,n,m.trans (congrArg G j)⟩

theorem turnBack (A : Label) :
    undo C hr x s (physical A) (physical A.symm) := by
  intro v t a e
  obtain ⟨y,i,l,j⟩ := wire (C := C) (hr := hr) (x := x) (s := s) A a e
  obtain ⟨z,o,n,m⟩ := wire (C := C) (hr := hr) (x := x) (s := s) A.symm i l
  rw [j,A.symm_apply_apply] at m
  exact ⟨⟨y,i,l⟩,⟨z,o,n,m⟩,(Held320.samePattern o a (n.trans e.symm) m).2.1⟩

theorem reversible (A : Label) :
    undo C hr x s (physical A) (physical A.symm) ∧
    undo C hr x s (physical A.symm) (physical A) := ⟨turnBack A,turnBack A.symm⟩

theorem serial (p : paid C hr x w s) (r : patternOf s = rest) (a : Pattern) :
    ∃ y, paid C hr x (line w a) y ∧ y.1 = s.1 ∧ patternOf y = direct a := by
  obtain ⟨e,g,i⟩ := Run326.alone p (Six335.count a.1)
  have f : signAt s 0 = base := congrArg Prod.fst r
  have b : signAt s 1 = base := congrArg Prod.snd r
  rw [f,b,Feed335.place] at i
  obtain ⟨j,k,l⟩ := Run326.alone e (Six335.count a.2)
  have one : signAt ((after 1)^[Six335.count a.1] s) 0 = base := congrArg Prod.fst i
  have two : signAt ((after 1)^[Six335.count a.1] s) 1 = a.1 := congrArg Prod.snd i
  rw [one,two] at l
  refine ⟨_,j,k.trans g,l.trans ?_⟩
  rcases a with ⟨⟨i₀,i₁⟩,j₀,j₁⟩
  cases i₀ <;> cases i₁ <;> cases j₀ <;> cases j₁ <;> decide

theorem ends (p : paid C hr x w s) (r : patternOf s = rest)
    (g : acts C hr x s u F) (a : Pattern) :
    ∃ t, paid C hr x (together w u a) t ∧ t.1 = s.1 ∧ patternOf t = F a := by
  obtain ⟨i,k,l⟩ := Actual335.load p (congrArg Prod.fst r) (congrArg Prod.snd r) a
  obtain ⟨t,j,d,e⟩ := g i k
  exact ⟨t,j,d,e.trans (congrArg F l)⟩

theorem equivalent (p : paid C hr x w s) (r : patternOf s = rest) (g : acts C hr x s u F)
    (a b : Pattern) :
    remaining C x (together w u a) = remaining C x (together w u b) ↔ F a = F b := by
  obtain ⟨_,j,k,l⟩ := ends p r g a
  obtain ⟨_,m,n,o⟩ := ends p r g b
  exact ⟨fun h => l.symm.trans ((Held320.recoverPattern j m h).trans o),
    fun h => (Held320.samePattern j m (k.trans n.symm) (l.trans (h.trans o.symm))).2.1⟩

end Seeker.Audit237
