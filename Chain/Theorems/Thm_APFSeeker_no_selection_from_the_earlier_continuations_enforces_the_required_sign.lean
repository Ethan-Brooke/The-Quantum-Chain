/-
APF Foundation Ledger — private research, Seeker 248
name: APFSeeker_no_selection_from_the_earlier_continuations_enforces_the_required_sign
title: Every nonempty source closed under the existing observations admits a mismatch at the original price
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Loader244 and Timing247.
statement: Every nonempty source closed under the existing observations admits a mismatch at the original price. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_chosen_word_serves_from_both_earlier_rooms_with_the_whole_original_bill

set_option autoImplicit false

namespace Seeker.Origin248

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

/-- Relate the input comparison to the actual two samples on the
executed original word without consulting the output of the writer. -/
theorem sampleIff (m : Memory) (i : Bool) :
    (∃ z, Executes step sample (entrance m i) z ∧
      fitsInput (pairOf (native (take (entrance m i)).2) (native z.2)) i) ↔ matched m i := by
  obtain ⟨y,_,_,_,_,_,u,_,r⟩ := sampleLaw (entrance m i)
  have raw : relative (entrance m i) = i := (rawCorner m i).2.2
  unfold matched
  rw [raw]
  constructor
  · rintro ⟨z,e,k⟩
    rw [(First224.separate sample e u).1 rfl] at k
    exact (r i).mp k
  · exact fun h => ⟨y,u,(r i).mpr h⟩

/-- On any earlier source whose domain and choice respect these observations,
one delivered entrance already gives both an agreement and a disagreement. -/
theorem split (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (P : Room → Prop) (closed : ∀ x y, alike x y → P x → P y)
    (choose : Room → Word Fr gTwo gTwo) (consistent : ∀ x y, alike x y → choose x = choose y)
    {x : Room} {m : Memory} {i : Bool} (hx : P x)
    (a : Executes step (choose x) x (entrance m i)) :
    ∀ b : Bool, ∃ y j, P y ∧ alike x y ∧ choose x = choose y ∧
      trial C hr y (choose y) m j ∧ (matched m j ↔ b = true) := by
  obtain ⟨r,y,h,e,t,f⟩ := pairedTrial C hc hr choose consistent a
  have self : alike x x := ⟨rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩
  intro b
  by_cases k : matched m i
  · cases b
    · exact ⟨y,!i,closed x y h hx,h,e,t,by simp [f,k]⟩
    · exact ⟨x,i,hx,self,rfl,r,by simp [k]⟩
  · cases b
    · exact ⟨x,i,hx,self,rfl,r,by simp [k]⟩
    · exact ⟨y,!i,closed x y h hx,h,e,t,by simp [f,k]⟩

theorem policyCase (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (P : Room → Prop) (closed : ∀ x y, alike x y → P x → P y)
    (policy : Tree (Word Fr gTwo gTwo) gTwo) {x : Room} {m : Memory} {i : Bool}
    (hx : P x) (a : Executes step (FieldContinuation.answer policy x) x (entrance m i)) :
    ∃ y j, P y ∧ trial C hr y (FieldContinuation.answer policy y) m j ∧
      ¬ ∃ z, Executes step sample (entrance m j) z ∧
        fitsInput (pairOf (native (take (entrance m j)).2) (native z.2)) j := by
  obtain ⟨y,j,p,_,_,t,e⟩ := split C hc hr P closed (FieldContinuation.answer policy)
    (fun _ _ h => h.2.2.2 _ policy) hx a false
  exact ⟨y,j,p,t,fun k => Bool.false_ne_true (e.mp ((sampleIff _ _).mp k))⟩

end Seeker.Origin248
