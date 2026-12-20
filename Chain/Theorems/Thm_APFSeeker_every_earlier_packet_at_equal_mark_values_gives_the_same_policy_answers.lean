/-
APF Foundation Ledger — private research, Seeker 254
name: APFSeeker_every_earlier_packet_at_equal_mark_values_gives_the_same_policy_answers
title: Any two earlier serviceable packets with equal mark values give every continuation tree the same answer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Side251 Reference252, Origins253 and Sib Counting.
statement: Any two earlier serviceable packets with equal mark values give every continuation tree the same answer. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_equal_observations_and_word_domains_survive_every_successful_attempt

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

theorem unrestricted {g : Ctx} {x y : St g} (h : ∀ C, InClass C g x = InClass C g y)
    {d : Ctx} (w : Word Fr g d) :
    (∃ s, Executes step w x s) ↔ ∃ t, Executes step w y t := by
  let C := calibration g (resource g ⟨d,w⟩)
  have p : C ≤ cap C g := le_self_add
  have k := (congrFun (h C) ⟨d,w⟩).to_iff
  exact ⟨fun a => (k.mp ⟨a,p⟩).1,fun b => (k.mpr ⟨b,p⟩).1⟩

theorem anchor (C : NNReal) {x : Room} (h : possible x) :
    Return.cls C x = Return.cls C (entrance x.2 true) := by
  obtain ⟨b,⟨d,i⟩,f⟩ := h
  let n := output (if i then rev d else d)
  have a : x = startAtGain n x.2 i := Prod.ext (Prod.ext (funext b) f) rfl
  have u := atCut (entrance x.2 i) (factors i i) (packetAt n i) n rfl rfl (Contact249.nonzero _) C
  refine ((congrArg (Return.cls C) a).trans u.symm).trans ?_
  cases i
  · have v := Source242.invariant C (0-3) (entrance x.2 false)
    rw [Origin248.otherEntrance] at v
    exact v.symm
  · rfl

theorem hiddenField {x y : Room} (hx : possible x) (hy : possible y)
    (a : bits x.2 = bits y.2) : observable x y := by
  have u := bitPair (x := x) (y := y) a
  refine ⟨(funext hx.1).trans (funext hy.1).symm,u,fun w => unrestricted (fun C => ?_) w⟩
  have lift {s t : Room} (k : Return.cls C s = Return.cls C t) :
      InClass C gTwo s = InClass C gTwo t :=
    congrArg (Quot.lift (InClass C gTwo) (fun _ _ e => e)) k
  exact (lift (anchor C hx)).trans ((ReturnTest.agree_gives_same_profile C
    (entrance x.2 true) (entrance y.2 true) ⟨rfl,u⟩).trans (lift (anchor C hy)).symm)

theorem allAnswers {x y : Room} (hx : possible x) (hy : possible y)
    (a : bits x.2 = bits y.2) {A : Type} (t : Tree A gTwo) :
    FieldContinuation.answer t x = FieldContinuation.answer t y :=
  noTreeDifference t (hiddenField hx hy a)

end Seeker.Source254
