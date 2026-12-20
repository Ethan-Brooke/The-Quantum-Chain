/-
APF Foundation Ledger — private research, Seeker 250
name: APFSeeker_every_finite_sequence_of_shared_turns_preserves_the_same_sign_and_first_contact
title: Any finite run of the original coupled knock preserves either relation at fixed whole cost
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, record 200, Origin248 and Contact249.
statement: Any finite run of the original coupled knock preserves either relation at fixed whole cost. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_joint_knock_preserves_a_correlated_pair_of_held_headings
import Theorems.Thm_APFSeeker_a_single_earlier_field_excludes_the_opposite_calibrated_preparation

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
theorem many (n : ℕ) (z : Room) (i b : Bool)
    (a : z = cutAt z.2 i) (h : stable z) (r : (view z).2.1 = aim (view z).1 b) :
    ∃ t, Executes step (turns n) z t ∧ t = cutAt t.2 i ∧ stable t ∧
      (view t).2.1 = aim (view t).1 b ∧ headRead t = (J^[n]) (headRead z) := by
  induction n generalizing z with
  | zero => exact ⟨z,rfl,a,h,r,rfl⟩
  | succ n ih =>
    obtain ⟨s,e,p,q,d,u⟩ := follow z i b a h r
    obtain ⟨t,w,x,y,f,g⟩ := ih s p q d
    have l : Executes step ((coupled).append (turns n)) z t :=
      (executes_append step _ _ _ _).mpr ⟨s,e,w⟩
    exact ⟨t,l,x,y,f,g.trans (congrArg (J^[n]) u)⟩

theorem readPair (s : Room) (b : Bool) (h : stable s)
    (r : (view s).2.1 = aim (view s).1 b) : tag s = b := by
  rw [Origin248.heldTag _ h,r]
  exact (show ∀ x : D, ∀ d : Bool, (x.1 == (aim x d).1) = d by decide) _ _

theorem afterShared (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x z : Room} {w : W} {i b : Bool} (a : Executes step w x z)
    (k : z = cutAt z.2 i) (h : stable z) (r : (view z).2.1 = aim (view z).1 b)
    (n : ℕ) :
    ∃ t, Executes step (turns n) z t ∧ t = cutAt t.2 i ∧ stable t ∧
      headRead t = (J^[n]) (headRead z) ∧ tag t = b ∧
      leg C hr x (w.append (turns n)) t.2 i ∧ (high t ↔ b = i) := by
  obtain ⟨t,u,l,d,f,g⟩ := many n z i b k h r
  have c := readPair t b d f
  have e : Executes step (w.append (turns n)) x t :=
    (executes_append step _ _ _ _).mpr ⟨z,a,u⟩
  have p := priced C hc hr (Eq.mp (congrArg (Executes step (w.append (turns n)) x) l) e)
  refine ⟨t,u,l,d,g,c,p,?_⟩
  have m : bothRows (cutAt t.2 i) ↔ high (cutAt t.2 i) := and_iff_right (low t.2 i)
  have m' : high (cutAt t.2 i) ↔ tag (cutAt t.2 i) = i :=
    m.symm.trans (((matchRule _ _ i).1.trans (and_iff_right (low t.2 i))).trans (timing _ i))
  have d' : tag (cutAt t.2 i) = b := (congrArg tag l).symm.trans c
  exact (congrArg high l).to_iff.trans (m'.trans (iff_of_eq (congrArg (· = i) d')))

end Seeker.Ancestry250
