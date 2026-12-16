/-
APF Foundation Ledger — private research, Seeker 208
name: APFSeeker_every_final_room_is_reachable_from_either_memory_on_the_same_already_paid_keys
title: A separate programmed native wire can restore the specified complete endpoint using the already paid mark addresses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Original OneWorld word rules, Seeker 138, 150, 173, 204, 205 and 207.
statement: A separate programmed native wire can restore the specified complete endpoint using the already paid mark addresses. The physical application uses the supplied original receiver only. Each alternative is a separately offered word.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_grid_and_book_make_the_same_results_available_at_every_prefix_budget

set_option autoImplicit false

namespace Seeker.Route208

open APFOne APFPaper1.Continuation APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Interface149 (eight)
open Seeker.Time185 Seeker.Frame194
open APFPaper6.TurnRule3 (Num4)
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Mass206 Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202 Seeker.Fixed204
open Seeker.Joint205
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickSecond madePairF gainPair)
open APFPaper6.TurnRule3 (V3)
open Seeker.Kept198 (word applyWire W runsWire)
open Seeker.Knock132 (after nativeWord)
open LawsOfForm
open Seeker.Mass207
open Seeker.Contact (Memory)

theorem wireBound (f : W) : charge (word f) ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0)
    (.wire APFMark.Inside.twoModulators f)) ∪ ∅ ⊆ keys
  simpa only [Finset.union_empty] using Dispatch.wireCost f

theorem program (m : Memory) (s : Room) :
    Executes step (word (literal m)) s (s.1,m) := by
  have r : APFMark.Inside.runWire APFMark.Inside.twoModulators.dims (literal m) s.2 = m := by
    apply Prod.ext
    · funext i
      exact APFMark.Inside.an_arrangement_written_as_an_expression_is_drawn_as_itself _ _ (m.1 i)
    · funext i
      exact APFMark.Inside.an_arrangement_written_as_an_expression_is_drawn_as_itself _ _ (m.2 i)
  exact ⟨_,⟨trivial,rfl⟩,Prod.ext rfl r⟩

theorem paidWire (f : W) (w : LocalWord) (K : Finset (Rec gTwo)) (paid : keys ⊆ K) :
    K ∪ charge (w.append (word f)) = K ∪ charge w := by
  rw [charge_append,← Finset.union_assoc]
  exact Finset.union_eq_left.mpr (Finset.Subset.trans (wireBound f)
    (Finset.Subset.trans paid Finset.subset_union_left))

theorem specifiedEnd {x y z : Room} (w : LocalWord)
    (e : Executes step w x z) (same : x.1 = y.1)
    (K : Finset (Rec gTwo)) (paid : keys ⊆ K) :
    Executes step ((loose w).append (word (literal z.2))) y z ∧
    K ∪ charge ((loose w).append (word (literal z.2))) = K ∪ charge w := by
  obtain ⟨v,h,r⟩ := replay w (y := y) e same
  refine ⟨(executes_append step _ _ _ _).mpr ⟨v,h,?_⟩,?_⟩
  · have k := program z.2 v
    rw [← r] at k
    exact k
  · rw [paidWire _ _ K paid,sameCharge]

theorem availableEnd (C : NNReal) (K T : Finset (Rec gTwo)) (paid : keys ⊆ K)
    (z : Room) {x y : Room} (same : x.1 = y.1) :
    reachable C K x z T → reachable C K y z T := by
  rintro ⟨w,e,r,b⟩
  obtain ⟨f,g⟩ := specifiedEnd w e same K paid
  exact ⟨_,f,g.trans r,b⟩

theorem sameEnds (C : NNReal) (K T : Finset (Rec gTwo)) (paid : keys ⊆ K)
    (z : Room) {x y : Room} (same : x.1 = y.1) :
    reachable C K x z T ↔ reachable C K y z T :=
  ⟨availableEnd C K T paid z same,availableEnd C K T paid z same.symm⟩

end Seeker.Route208
