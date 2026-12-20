/-
APF Foundation Ledger — private research, Seeker 253
name: APFSeeker_a_finite_table_of_twenty_cell_values_can_be_drawn_by_one_original_wire
title: One wire of the supplied world realizes every finite Boolean table of its cell values
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Side251 and Reference252.
statement: One wire of the supplied world realizes every finite Boolean table of its cell values. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheEarlierFieldAndTheValuesOfTheTwentyIncomingCells

set_option autoImplicit false

namespace Seeker.Origins253

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD rev J)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord after)
open APFSib.JointSheets
open Seeker.Sheet222 (joint eqSign)
open Seeker.Test231 (twice testWord checked finish)
open Seeker.Homes223 (toJ toN)
open Seeker.Read246
open APFTwoG.TwoWays (firstOpen jcmul)
open LawsOfForm APFOccupant.AnyRings APFOccupant.RingWords
open APFMark.Inside (Wire twoModulators runWire drawCell readsCell firstOf secondOf signZ)

open Seeker.Timing247
open Seeker.Source242 (partner everyWord fragment)
open APFOne.FieldContinuation (Tree)

open Seeker.Origin248 (bottom entrance)
open Seeker.Raw243 (headings)
open Seeker.Knock132 (heldAfter nativeRuns nativeCost)
open Seeker.Source241 (actualTurn opposed alive)
open Seeker.Five097 (canonical97)

open Seeker.Contact249
open Seeker.Origin248 (earlierSign turns counts)
open APFPaper6.TwoWaysGrid (JField)
open Seeker.Ancestry250
open APFOccupant.RingWordsSpread (RMove)
open APFSib.K2OnTallies (sMove sRun)
open APFOccupant APFSib.FormInSteps
open Seeker.Side251 (reading rawPair nativeRound)
open APFMark.Inside (modulator knockIn cellIn ringWireIn feedBack)
open APFMark.Wired (a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part)
open Seeker.Reference252 (saved localRing contactReadings named252)
open APFMark.Inside (knockFirstWire knockSecondWire)

theorem atSlot (m : Memory) (j : Slot) :
    bitRead m (slotExpr j) = bits m j := by
  cases j with
  | inl i => fin_cases i <;> rfl
  | inr i => fin_cases i <;> rfl

theorem literalBit (j : Slot) (b : Bool) :
    ∃ e : Expr, ∀ m : Memory, bitRead m e = true ↔ bits m j = b := by
  cases b
  · refine ⟨.cross (slotExpr j),fun m => ?_⟩
    change (!bitRead m (slotExpr j)) = true ↔ _
    rw [atSlot]
    exact (show ∀ a : Bool, (!a) = true ↔ a = false by decide) _
  · exact ⟨slotExpr j,fun m => by rw [atSlot]⟩

theorem mask (v : Bits) (S : Finset Slot) :
    ∃ e : Expr, ∀ m : Memory, bitRead m e = true ↔ ∀ j ∈ S, bits m j = v j := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨.cross .blank,fun _ => iff_of_true rfl (by simp)⟩
  | @insert i S _ ih =>
    obtain ⟨a,u⟩ := literalBit i (v i)
    obtain ⟨b,t⟩ := ih
    refine ⟨Test231.allOf a b,fun m => ?_⟩
    have k : bitRead m (Test231.allOf a b) = true ↔ bitRead m a = true ∧ bitRead m b = true :=
      (show ∀ x y : Bool, (!( (!x) || (!y))) = true ↔ x = true ∧ y = true by decide)
        (bitRead m a) (bitRead m b)
    rw [k,u,t,Finset.forall_mem_insert]

theorem point (v : Bits) :
    ∃ e : Expr, ∀ m : Memory, bitRead m e = true ↔ bits m = v := by
  obtain ⟨e,t⟩ := mask v Finset.univ
  refine ⟨e,fun m => (t m).trans ?_⟩
  exact ⟨fun a => funext fun i => a i (Finset.mem_univ _),fun h j _ => congrFun h j⟩

theorem disjunction (S : Finset Bits) :
    ∃ e : Expr, ∀ m : Memory, bitRead m e = true ↔ bits m ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨.blank,fun _ => iff_of_false Bool.false_ne_true (Finset.notMem_empty _)⟩
  | @insert v S _ ih =>
    obtain ⟨a,u⟩ := point v
    obtain ⟨b,t⟩ := ih
    refine ⟨.beside a b,fun m => ?_⟩
    change (bitRead m a || bitRead m b) = true ↔ _
    rw [Bool.or_eq_true,u,t,Finset.mem_insert]

theorem truthFunction (f : Bits → Bool) :
    ∃ e : Expr, ∀ m : Memory, bitRead m e = f (bits m) := by
  classical
  obtain ⟨e,h⟩ := disjunction (Finset.univ.filter fun v => f v = true)
  exact ⟨e,fun m => Bool.eq_iff_iff.mpr (by simp only [h,Finset.mem_filter,
    Finset.mem_univ,true_and])⟩

theorem truthWire (F : Bits → Bits) :
    ∃ u : Wire twoModulators.dims, ∀ m,
      bits (runWire twoModulators.dims u m) = F (bits m) := by
  choose e h using fun j : Slot => truthFunction (fun v => F v j)
  refine ⟨(fun i => e (.inl i),fun j => e (.inr j)),fun m => ?_⟩
  funext j
  cases j with
  | inl i => exact h (.inl i) m
  | inr i => exact h (.inr i) m

end Seeker.Origins253
