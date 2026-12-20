/-
APF Foundation Ledger — private research, Seeker 250
name: APFSeeker_the_companion_residue_is_necessary_and_sufficient_for_agreement_through_the_next_joint_turn
title: Agreement at two consecutive shared orientations reads the companion count exactly modulo four
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, record 200, Origin248 and Contact249.
statement: Agreement at two consecutive shared orientations reads the companion count exactly modulo four. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_lower_match_fixes_the_first_rings_independent_turns_modulo_four
import Theorems.Thm_APFSeeker_every_finite_sequence_of_shared_turns_preserves_the_same_sign_and_first_contact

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
theorem onChart {s : Room} {i : Bool} {d : D} {a b : ℕ} (h : chart i d a b s)
    (k : a % 4 = 0) :
    high s ↔ (d.1 == (along b d).1) = i := by
  have t : tag s = (d.1 == (along b d).1) := by
    rw [Origin248.heldTag _ h.1,h.2.2.2.1,h.2.2.2.2,(period a d).mpr k]
  have p := (firstIff h).2.mpr k
  have m : bothRows (cutAt s.2 i) ↔ high (cutAt s.2 i) := and_iff_right (low s.2 i)
  have u : high (cutAt s.2 i) ↔ tag (cutAt s.2 i) = i :=
    m.symm.trans (((matchRule _ _ i).1.trans (and_iff_right (low s.2 i))).trans (timing _ i))
  have v := (congrArg tag p).symm.trans t
  exact (congrArg high p).to_iff.trans (u.trans (iff_of_eq (congrArg (· = i) v)))

theorem residuePair (d : D) (b : ℕ) (i : Bool) :
    ((d.1 == (along b d).1) = i ∧ ((J d).1 == (along b (J d)).1) = i ↔
      b % 4 = if i then 0 else 2) ∧
    ((((d.1 == (along b d).1) = i) ↔ ¬ ((J d).1 == (along b (J d)).1) = i) ↔
      b % 2 = 1) := by
  unfold along
  rw [rotation b d,rotation b (J d),show b % 2 = (b % 4) % 2 by omega]
  have k : ∀ (x : D) (n : Fin 4) (j : Bool),
      ((x.1 == ((J^[n.val]) x).1) = j ∧ ((J x).1 == ((J^[n.val]) (J x)).1) = j ↔
        n.val = if j then 0 else 2) ∧
      ((((x.1 == ((J^[n.val]) x).1) = j) ↔ ¬ ((J x).1 == ((J^[n.val]) (J x)).1) = j) ↔
        n.val % 2 = 1) := by decide +kernel
  exact k d ⟨b % 4,Nat.mod_lt _ (by decide)⟩ i

theorem twoViews {s : Room} {i : Bool} {d : D} {a b : ℕ} (h : chart i d a b s)
    (k : a % 4 = 0) :
    (inStep s ↔ b % 4 = if i then 0 else 2) ∧
    ((high s ↔ ¬ high (nextBoth s)) ↔ b % 2 = 1) := by
  unfold inStep
  rw [onChart h k,onChart (jointChart h).2 k]
  exact residuePair d b i

end Seeker.Ancestry250
