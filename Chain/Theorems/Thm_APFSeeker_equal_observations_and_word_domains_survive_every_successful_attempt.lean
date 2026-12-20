/-
APF Foundation Ledger — private research, Seeker 254
name: APFSeeker_equal_observations_and_word_domains_survive_every_successful_attempt
title: Every successful attempt preserves agreement of mark values, books and word domains
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Side251 Reference252, Origins253 and Sib Counting.
statement: Every successful attempt preserves agreement of mark values, books and word domains. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheClockAndTheIncomingSign

set_option autoImplicit false

namespace Seeker.Source254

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
open Seeker.Origins253
open APFOne.FieldContinuation (answer terminal)
open APFSib.Counting

theorem observedList {g : Ctx} {x y : St g} (h : observable x y) :
    SignInputs.listed x = SignInputs.listed y := by
  funext f
  obtain ⟨f,(⟨j,rfl⟩|⟨j,rfl⟩)⟩ := f
  · cases j <;> exact congrFun h.1 _
  · exact APFMark.Inside.states_that_agree_in_value_at_every_cell_have_every_side_alike
      g.2.dims g.2.content x.2 y.2 h.2.1.1 h.2.1.2 j

theorem tailDomain {g d k : Ctx} {x : St g} {z : St d} {w : Word Fr g d}
    (a : Executes step w x z) (v : Word Fr d k) :
    (∃ u, Executes step v z u) ↔ ∃ u, Executes step (w.append v) x u := by
  constructor
  · rintro ⟨u,t⟩
    exact ⟨u,(executes_append step _ _ _ _).mpr ⟨z,a,t⟩⟩
  · rintro ⟨u,t⟩
    obtain ⟨z',b,k'⟩ := (executes_append step _ _ _ _).mp t
    have e := (Origin248.endOf w a).symm.trans (Origin248.endOf w b)
    exact ⟨u,e.symm ▸ k'⟩

theorem nextObservation {g d : Ctx} {x y : St g} (h : observable x y)
    {w : Word Fr g d} {z t : St d} (a : Executes step w x z) (b : Executes step w y t) :
    observable z t := by
  refine ⟨?_,reflectWord w a b h.2.1,fun v => ?_⟩
  · funext k
    exact Bool.eq_iff_iff.mpr ((First224.bookLaw w a k).trans
      ((or_congr (iff_of_eq (congrArg (· = true) (congrFun h.1 k))) Iff.rfl).trans
        (First224.bookLaw w b k).symm))
  · exact (tailDomain a v).trans ((h.2.2 (w.append v)).trans (tailDomain b v).symm)

theorem noTreeDifference {A : Type} {g : Ctx} (t : Tree A g)
    {x y : St g} (h : observable x y) :
    FieldContinuation.answer t x = FieldContinuation.answer t y := by
  classical
  induction t with
  | leaf => rfl
  | look test yes no ih jh =>
    simp only [FieldContinuation.answer,observedList h,ih h,jh h]
  | attempt C w yes no ih jh =>
    have u : InClass C _ x ⟨_,w⟩ ↔ InClass C _ y ⟨_,w⟩ :=
      and_congr_left fun _ => h.2.2 w
    by_cases p : InClass C _ x ⟨_,w⟩
    · obtain ⟨z,a⟩ := p.1
      obtain ⟨s,b⟩ := (u.mp p).1
      change Executes step w x z at a
      change Executes step w y s at b
      simp only [FieldContinuation.answer,if_pos p,if_pos (u.mp p),
        Origin248.endOf w a,Origin248.endOf w b]
      exact ih (nextObservation h a b)
    · simp only [FieldContinuation.answer,if_neg p,if_neg (mt u.mpr p)]
      exact jh h

end Seeker.Source254
