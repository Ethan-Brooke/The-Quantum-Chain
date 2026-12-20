/-
APF Foundation Ledger — private research, Seeker 253
name: APFSeeker_a_preserved_first_ring_suffices_exactly_when_the_held_sources_encode_the_incoming_sign
title: The field sign alone controls existence of a companion wire on held lower inputs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Side251 and Reference252.
statement: The field sign alone controls existence of a companion wire on held lower inputs. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_B06_trial_can_use_a_mark_expression_to_match_the_incoming_sign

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

theorem encodeSign (P : Room → Prop) :
    signDetermined P ↔ ∃ e : Expr, ∀ x, P x → bitRead x.2 e = earlierSign x.1.2 := by
  classical
  constructor
  · intro d
    let g : Bits → Bool := fun b => decide (∃ x, P x ∧ bits x.2 = b ∧ earlierSign x.1.2 = true)
    obtain ⟨e,k⟩ := truthFunction g
    refine ⟨e,fun x hx => ?_⟩
    rw [k]
    apply Bool.eq_iff_iff.mpr
    simp only [g,decide_eq_true_eq]
    exact ⟨fun ⟨y,hy,a,r⟩ => (d x y hx hy a.symm).trans r,fun b => ⟨x,hx,rfl,b⟩⟩
  · rintro ⟨e,t⟩ x y hx hy a
    obtain ⟨p,q⟩ := bitPair (x := x) (y := y) a
    let u : Wire twoModulators.dims := (fun _ => e,fun _ => .blank)
    have h := APFMark.Words.a_wire_takes_states_that_agree_in_value_to_states_that_agree
      twoModulators u x.2 y.2 p q
    exact (t x hx).symm.trans ((h.1 0).trans (t y hy))

theorem heldCriterion (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (P : Room → Prop)
    (h : installed P) :
    (∃ w, fitsAll C hr P w) ↔ signDetermined P ∧
      ∃ e, preservesFirst (arrange e) ∧ fitsAll C hr P (useWire (arrange e)) := by
  constructor
  · rintro ⟨w,t⟩
    have d := markNecessity t
    obtain ⟨e,f⟩ := (encodeSign P).mp d
    refine ⟨d,e,untouched e,fun x hx => ?_⟩
    obtain ⟨st,i,eq⟩ := h x hx
    have a : Executes step (.nil gTwo) x (cutAt x.2 i) := eq
    exact matching C hc hr a ((congrArg stable eq).to_iff.mp st) (f x hx)
  · rintro ⟨_,_,_,t⟩
    exact ⟨_,t⟩

theorem named253 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (P : Room → Prop)
    (h : installed P) :
    (∃ e, preservesFirst (arrange e) ∧ fitsAll C hr P (useWire (arrange e))) ↔
    signDetermined P := by
  refine ⟨fun ⟨_,_,t⟩ => markNecessity t,fun d => ?_⟩
  have l (x : Room) (hx : P x) : lowerRun C hr x (.nil gTwo) := by
    obtain ⟨_,i,eq⟩ := h x hx
    have a : Executes step (.nil gTwo) x (cutAt x.2 i) := eq
    exact ⟨_,_,priced C hc hr a⟩
  obtain ⟨u,f⟩ := (oneMoreSign C hc hr l).mpr d
  exact ((heldCriterion C hc hr P h).mp ⟨useWire u,f⟩).2

end Seeker.Origins253
