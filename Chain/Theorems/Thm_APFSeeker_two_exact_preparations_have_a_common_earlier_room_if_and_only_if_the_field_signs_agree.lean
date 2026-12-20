/-
APF Foundation Ledger — private research, Seeker 250
name: APFSeeker_two_exact_preparations_have_a_common_earlier_room_if_and_only_if_the_field_signs_agree
title: Common ancestry of exact calibrated preparations is equivalent to equality of their field signs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, record 200, Origin248 and Contact249.
statement: Common ancestry of exact calibrated preparations is equivalent to equality of their field signs. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_continuation_class_contains_disjoint_preparation_histories
import Theorems.Thm_APFSeeker_the_joint_knock_preserves_a_correlated_pair_of_held_headings

set_option autoImplicit false

namespace Seeker.Ancestry250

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
theorem orbitStep (x : D) (i : Bool) (k : ℕ) :
    (turnField^[k]) (inlet (packetAt (output (if i then rev x else x)) i)) =
      inlet (packetAt (output (if i then rev ((J^[k]) x) else (J^[k]) x)) i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,atTurn,rotates,Function.iterate_succ_apply']

theorem four (x y : D) : ∃ k : ℕ, k < 4 ∧ (J^[k]) x = y := by
  have d : ∀ u v : D, u = v ∨ J u = v ∨ J (J u) = v ∨ J (J (J u)) = v := by decide
  rcases d x y with a|a|a|a
  · exact ⟨0,by decide,a⟩
  · exact ⟨1,by decide,a⟩
  · exact ⟨2,by decide,a⟩
  · exact ⟨3,by decide,a⟩

theorem sameSign (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m n : Memory) (i : Bool) :
    ∃ k : ℕ, k < 4 ∧ leg C hr (cutAt m i) (prepare k n) n i := by
  obtain ⟨k,h,t⟩ := four (headRead (entrance m i)) (headRead (entrance n i))
  have u := orbitStep (headRead (entrance m i)) i k
  rw [t] at u
  exact ⟨k,h,priced C hc hr (restore _ _ _ k (fun _ => rfl) u)⟩

theorem commonIff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m n : Memory) (i j : Bool) :
    (∃ x, reachable C hr x m i ∧ reachable C hr x n j) ↔ i = j := by
  constructor
  · rintro ⟨_,p,q⟩
    exact (residue p).1.symm.trans (residue q).1
  · intro h
    subst j
    obtain ⟨k,_,a⟩ := sameSign C hc hr m n i
    exact ⟨cutAt m i,itself C hc hr m i,prepare k n,a⟩

theorem fromAnyAncestor (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x : Room} {m : Memory} {i : Bool} (h : reachable C hr x m i) (n : Memory) (j : Bool) :
    reachable C hr x n j ↔ j = earlierSign x.1.2 := by
  constructor
  · exact fun a => (residue a).1.symm
  · intro u
    have e := u.trans (residue h).1
    rw [e]
    obtain ⟨k,_,p,_⟩ := sameSign C hc hr m n i
    obtain ⟨w,q,_⟩ := h
    exact ⟨w.append (prepare k n),priced C hc hr
      ((executes_append step _ _ _ _).mpr ⟨_,q,p⟩)⟩

end Seeker.Ancestry250
