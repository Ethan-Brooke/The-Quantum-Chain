/-
APF Foundation Ledger — private research, Seeker 247
name: APFSeeker_the_incoming_cell_picks_out_a_unique_residue_but_original_service_allows_every_delay
title: Every delay serves and only the raw relative sign determines the matched residue of the delay
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Past245 and Read246.
statement: Every delay serves and only the raw relative sign determines the matched residue of the delay. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_independent_source_bit_is_a_concrete_sign_relation_in_one_cell_before_any_knock
import Theorems.Thm_APFSeeker_waiting_a_whole_number_of_knocks_is_an_original_word_with_both_places_still_held
import Theorems.Thm_APFSeeker_one_fixed_prefix_delivers_the_exact_table_if_and_only_if_the_source_sign_agrees

set_option autoImplicit false

namespace Seeker.Timing247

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

/-- A timing law for the calibrated products, and a service control on
every delay, including all the mismatched ones. -/
theorem allDelays (n : ℕ) (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    let p := factors i i
    let s := source m p
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    relative s = i ∧
    ∃ u z : Room, Executes step (pause n) s u ∧ stable u ∧
      Executes step twiceHere u z ∧ stable z ∧ z.1 = s.1 ∧
      (fitsInput (pairOf (native u.2) (native z.2)) i ↔ n % 4 = if relative s then 0 else 2) ∧
      Executes step (reset.append (FieldLap130.lap false)) z (launch p) ∧
      reaches C hr (launch p) ∧ InClass C gTwo s ⟨gTwo,cycleWord n⟩ ∧
      history C hr s (cycleWord n) (ready (launch p)) keys 3 := by
  intro p s
  obtain ⟨own,pr,word,_⟩ := oldHistory C hc hr i m
  obtain ⟨u,z,a,b,c,d,g,e,k,l⟩ := waiting n s
  have book : ∀ r, z.1.1 r = false := by rw [g]; exact fun _ => rfl
  have grid : z.1.2 = inlet p := congrArg Prod.snd g
  have raw : relative s = i := (rawCorner m i).2.2
  refine ⟨own,pr,word,raw,u,z,a,b,c,d,g,?_,closeNow C hc hr p
    ⟨(oldControl i).1,(oldControl i).2.1⟩ (delayed n) e k book grid⟩
  rw [raw]
  exact l i

theorem noTimer (m : Memory) (t : FieldContinuation.Tree ℕ gTwo) :
    ¬ ∀ i : Bool, let s := source m (factors i i)
      FieldContinuation.answer t s % 4 = if relative s then 0 else 2 := by
  intro h
  have a := h false
  have b := h true
  dsimp only at a b
  rw [(rawCorner m false).2.2, oldPolicy t m] at a
  rw [(rawCorner m true).2.2] at b
  exact (by decide : (2 : ℕ) ≠ 0) (a.symm.trans b)

end Seeker.Timing247
