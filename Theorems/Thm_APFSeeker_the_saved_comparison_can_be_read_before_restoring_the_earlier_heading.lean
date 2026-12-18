/-
APF Foundation Ledger — private research, Seeker 252
name: APFSeeker_the_saved_comparison_can_be_read_before_restoring_the_earlier_heading
title: Two positive offers read the captured sign and either success keeps all three original keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200 Injective106, Contact249, Ancestry250 and Side251.
statement: Two positive offers read the captured sign and either success keeps all three original keys. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_earlier_heading_is_read_again_by_three_further_knocks_under_the_same_bill
import Theorems.Thm_APFSeeker_the_two_held_guards_and_the_actual_product_table_are_internal_at_first_contact

set_option autoImplicit false

namespace Seeker.Reference252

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

theorem pairFlag (m : Memory) (r : Ring)
    (h : partnerOf r = secondOf m) (v : r = firstOf m) (b : Bool) :
    value (m.1 (if b then 0 else 1)) = true ↔ saved r = b := by
  have e : m.1 1 = Form.cross (r.1 0) := congrFun (congrArg Prod.fst h.symm) 0
  cases b
  · change value (m.1 1) = true ↔ _
    rw [e]
    change (!saved r) = true ↔ _
    exact (show ∀ u : Bool, (!u) = true ↔ u = false by decide) _
  · rw [v]
    exact Iff.rfl

theorem offered (s : Room) (b : Bool) :
    let y := startRow s
    let j : Fin 2 := if b then 0 else 1
    (∃ z, Executes step (observe j) y z) ↔ saved (localRing s) = b := by
  intro y j
  have same : (∃ z, Executes step (observe j) y z) ↔ Executes step (observe j) y y := by
    constructor
    · rintro ⟨_,_,⟨v,_⟩,_⟩
      exact (observeIff y j).mpr v
    · exact fun e => ⟨_,e⟩
  rw [same,observeIff]
  exact pairFlag y.2 (localRing s) (earlierRing s).2.2 rfl b

theorem readAndReturn (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x : Room} {w : W} {m : Memory} {i b : Bool} (e : Executes step w x (cutAt m i))
    (h : saved (localRing (cutAt m i)) = b) :
    let s := cutAt m i
    let j : Fin 2 := if b then 0 else 1
    let k := ((w.append lower).append (observe j)).append three
    let p := packetAt (gainFor m i) i
    Executes step (observe j) (startRow s) (startRow s) ∧
    Executes step k x (returned s) ∧ reading (returned s) 0 = unturned (localRing s) ∧
    full C hr (returned s) p ∧ InClass C gTwo x ⟨gTwo,k⟩ ∧
    InClass C gTwo x ⟨gTwo,k.append service⟩ ∧
    history C hr x (k.append service) (ready (launch p)) keys 3 := by
  intro s j k p
  obtain ⟨_,_,⟨g,_⟩,_⟩ := (offered s b).mpr h
  have o : Executes step (observe j) (startRow s) (startRow s) :=
    (observeIff _ _).mpr g
  have a : Executes step (w.append lower) x (startRow s) :=
    (executes_append step _ _ _ _).mpr ⟨_,e,(east s).1.1⟩
  have c : Executes step ((w.append lower).append (observe j)) x (startRow s) :=
    (executes_append step _ _ _ _).mpr ⟨_,a,o⟩
  have v : Executes step k x (returned s) :=
    (executes_append step _ _ _ _).mpr ⟨_,c,(actualLoop s).1.1⟩
  obtain ⟨_,r,_,f,_⟩ := paidLoop C hc hr e
  have f0 := f
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,t⟩ := f
  have cut : returned s = startAtGain (gainFor m i) (returned s).2 i :=
    Prod.ext (actualLoop s).2.1.2.2 rfl
  have u := Eq.mp (congrArg (Executes step k x) cut) v
  have t' := Eq.mp (congrArg (fun z => history C hr z service (ready (launch p)) keys 3) cut) t
  obtain ⟨ok,all⟩ := spend C hc hr k service u t'
  exact ⟨o,v,r,f0,ok,all.2.2.2.2.1.mpr (Fork240.capacity C hc),all⟩

end Seeker.Reference252
