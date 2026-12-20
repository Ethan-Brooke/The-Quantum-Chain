/-
APF Foundation Ledger — private research, Seeker 269
name: APFSeeker_no_decoder_of_the_written_room_restores_the_two_actual_continuation_answers
title: A paid continuation distinguishes the two inputs that reach one written room and one finish
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on instrument accounting, TwoWaysGrid, Raw267 and Balance268.
statement: A paid continuation distinguishes the two inputs that reach one written room and one finish. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_write_can_be_inverted_with_exactly_the_omitted_data
import Theorems.Thm_APFSeeker_the_prewrite_test_keeps_the_full_task_and_the_exact_spent_union

set_option autoImplicit false

namespace Seeker.Remainder269

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Home263 (home)
open Seeker.Match128 (six)
open Seeker.Reference252 (localRing current unturned)
open Seeker.Contact249 (output headRead)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D J)

open Seeker.Raw267 (arrival here incoming reference rows)
open Seeker.FieldLap130 (afterLap lap)
open Seeker.Order264 (toCorner meet)

theorem lostField (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    let u := incoming m true false
    let v := incoming m true true
    let w := written (start m true false)
    step gTwo gTwo (TurnWriter.writer site) u w ∧ step gTwo gTwo (TurnWriter.writer site) v w ∧
    kept u.1.2 = kept v.1.2 ∧ rest u.1.2 ≠ rest v.1.2 ∧
    u.1.1 Write259.key = false ∧ v.1.1 Write259.key = true := by
  intro u v w
  obtain ⟨_,_,_,_,_,_,_,a,b,_,_,_,_,c,_,_⟩ := Raw267.earlier C hc hr m false
  obtain ⟨_,_,_,_,_,_,_,d,e,_,_,_,_,f,z,_⟩ := Raw267.earlier C hc hr m true
  rw [z] at d
  have eq : kept u.1.2 = kept v.1.2 := congrArg (fun r : Room => r.1.2) z.symm
  refine ⟨a,d,eq,?_,b,e⟩
  intro h
  have k := splitField u.1.2
  rw [eq,h,splitField] at k
  have changeHome : here v = here u := congrFun (congrFun k site) site
  have live : Raw267.definite (here v) := f.mpr rfl
  rw [changeHome] at live
  exact Bool.false_ne_true (c.mp live)

theorem mustSeparate (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    {D : Type} (extra : Room → D) (read : Room → Room → D → Prop)
    (faithful : ∀ e : Bool,
      let x := start m true e
      read (written x) (ready x) (extra (incoming m true e)) ↔
        InClass C gTwo (src m) ⟨gTwo,offered m e⟩) :
    extra (incoming m true false) ≠ extra (incoming m true true) := by
  intro h
  have criterion (e : Bool) := (faithful e).trans
    (boundary C hc hr m e).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have p := criterion false
  have n := criterion true
  obtain ⟨a,b⟩ := Home263.omission m true
  rw [a,b,← h] at n
  exact (by decide : true ≠ false) (n.mp (p.mpr rfl))

theorem noRoomRead (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    ¬ ∃ read : Room → Room → Prop, ∀ e : Bool,
      let x := start m true e
      read (written x) (ready x) ↔ InClass C gTwo (src m) ⟨gTwo,offered m e⟩ := by
  rintro ⟨read,h⟩
  exact mustSeparate C hc hr m (fun _ => ()) (fun w f _ => read w f) h rfl

end Seeker.Remainder269
