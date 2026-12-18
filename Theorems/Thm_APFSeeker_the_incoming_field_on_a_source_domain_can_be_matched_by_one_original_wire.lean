/-
APF Foundation Ledger — private research, Seeker 253
name: APFSeeker_the_incoming_field_on_a_source_domain_can_be_matched_by_one_original_wire
title: A single mark wire matches both signs across any eligible domain with a field fixed by cell values
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Side251 and Reference252.
statement: A single mark wire matches both signs across any eligible domain with a field fixed by cell values. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_fixed_original_process_cannot_distinguish_equal_mark_values_in_its_later_marks
import Theorems.Thm_APFSeeker_a_finite_table_of_twenty_cell_values_can_be_drawn_by_one_original_wire
import Theorems.Thm_APFSeeker_the_calibrated_blank_inlet_has_exactly_eight_possible_earlier_fields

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

theorem classify {P : Room → Prop} (h : ∀ x, P x → possible x) (u : singleValued P) :
    ∃ g : Bits → Label, ∀ x, P x → x.1.2 = feed (g (bits x.2)) := by
  classical
  have fiber (b : Bits) : ∃ p, ∀ x : Room, P x → bits x.2 = b → x.1.2 = feed p := by
    by_cases t : ∃ x : Room, P x ∧ bits x.2 = b
    · obtain ⟨x,hx,hb⟩ := t
      obtain ⟨p,eq⟩ := (h x hx).2
      exact ⟨p,fun y hy q => (u y x hy hx (q.trans hb.symm)).trans eq⟩
    · exact ⟨((false,false),false),fun x hx hb => (t ⟨x,hx,hb⟩).elim⟩
  choose g hg using fiber
  exact ⟨g,fun x hx => hg _ x hx rfl⟩

theorem targetValues (m : Memory) (p : Label) (a : bits m = bits (target p)) :
    gainFor m p.2 = output (if p.2 then rev p.1 else p.1) ∧
    tag (cutAt m p.2) = p.2 := by
  let q := packetAt (gainFor m p.2) p.2
  have e : reflects (cutAt m p.2) (source (target p) q) := bitPair a
  obtain ⟨h,t⟩ := sameHeadTag e
  obtain ⟨r,b⟩ := chosen q p.1 p.2
  have g : headRead (cutAt m p.2) = p.1 := h.trans r
  have j := inputGain (cutAt m p.2) p.2
  rw [g] at j
  exact ⟨j,t.trans b⟩

theorem straight (x : Room) (p : Label) (u : Wire twoModulators.dims)
    (a : ∀ r, x.1.1 r = false) (b : x.1.2 = feed p)
    (f : bits (runWire twoModulators.dims u x.2) = bits (target p)) :
    let m := runWire twoModulators.dims u x.2
    Executes step (useWire u) x (cutAt m p.2) ∧ tag (cutAt m p.2) = p.2 := by
  intro m
  obtain ⟨g,t⟩ := targetValues m p f
  have e : x.1.2 = inlet (packetAt (gainFor m p.2) p.2) := by rw [g]; exact b
  have z : (x.1,m) = cutAt m p.2 := Prod.ext (Prod.ext (funext a) e) rfl
  have r : Executes step (useWire u) x (x.1,m) := ⟨_,⟨trivial,rfl⟩,rfl⟩
  exact ⟨Eq.mp (congrArg (Executes step (useWire u) x) z) r,t⟩

theorem chargeMatch (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x : Room} {w : W} {m : Memory} {i : Bool} (a : Executes step w x (cutAt m i))
    (b : tag (cutAt m i) = i) : bothRun C hr x w := by
  have e := earlier a
  have s := (contactReadings (cutAt m i)).2.2.2.2.trans b
  have d := Reference252.decode (low m i)
  exact ⟨m,i,priced C hc hr a,s.trans e.2.2.2.symm,d.2.2.2.mpr (s.trans d.1.symm)⟩

theorem oneWire (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (g : Bits → Label) :
    ∃ u : Wire twoModulators.dims, ∀ x : Room, (∀ r, x.1.1 r = false) →
      x.1.2 = feed (g (bits x.2)) → bothRun C hr x (useWire u) := by
  obtain ⟨u,t⟩ := truthWire (fun v => bits (target (g v)))
  refine ⟨u,fun x a b => ?_⟩
  obtain ⟨z,r⟩ := straight x _ u a b (t x.2)
  exact chargeMatch C hc hr z r

end Seeker.Origins253
