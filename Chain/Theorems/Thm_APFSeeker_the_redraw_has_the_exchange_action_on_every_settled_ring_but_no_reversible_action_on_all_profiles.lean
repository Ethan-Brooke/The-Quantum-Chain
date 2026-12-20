/-
APF Foundation Ledger — private research, Seeker 305
name: APFSeeker_the_redraw_has_the_exchange_action_on_every_settled_ring_but_no_reversible_action_on_all_profiles
title: Agreement on settled inputs does not give a reverse on every profile
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, B01, B06, R115, R193, Sib 610, master 215307ec and Seeker 304.
statement: The same native redraw agrees with the physical exchange for every settled first ring, yet merges two originally reached profiles. One of the latter starts is unsettled.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_merger_excludes_every_reversible_representative_while_both_exchanges_are_the_same_hold

set_option autoImplicit false

namespace Seeker.Physical305
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Domain089 (context89)
open Seeker.Prepare150 (reached)
open Seeker.Time185 (startLeg)
open Seeker.Origin188
open APFOne.ReturnTest APFOne.TurnWriter
open Seeker.Timing299
open APFPaper5.K2 (heldFamily recordedClass)

open Seeker.Record300
open APFMark.Inside (twoModulators Wire)
open APFPaper5.K1.SideAndRing (held)
open Seeker.Split150 (tick)
open APFSib.E4Ring (ofCode)
open Seeker.Interface149 (input eight)
open Seeker.Prepare150 (nextPhase atPhase knocks)

open Seeker.Latch301
open APFPaper1.Enforce
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord KeepsNoRecord)

open Seeker.Recovery302
open APFSib.Basement (HeldOnD ReEnters)
open APFMark.Inside (runWire)

open Seeker.Reentry303

open Seeker.Return304
open APFPaper5.K2 (ExecutesAs)

variable {C : NNReal}


/-- The free redraw and exchange agree for every later B01 test on held inputs. -/
theorem onSettled (C : NNReal) (s : Room) (h : held (context89 s.2 0))
    (z : State C gTwo) :
    Executes (imageStep C) (once true) (project C s) z ↔
      Executes (imageStep C) (once false) (project C s) z := by
  have eq : project C (advance true s) = project C (advance false s) :=
    sameObject.mpr (agree_gives_same_profile C _ _ (sameHeld s h))
  exact (lifted (u := wiring true) (Reentry303.free true) s z).trans
    ((iff_of_eq (congrArg (fun t => z = t) eq)).trans
      (lifted (u := wiring false) (Reentry303.free false) s z).symm)

/-- Physical noninvertibility follows from a pair of actual runs. It does
not require general completeness of the projected step semantics. -/
theorem noRepresentative {x y : Bool → Room} {w : LocalWord}
    (sep : InClass C gTwo (x true) ≠ InClass C gTwo (x false))
    (merged : InClass C gTwo (y true) = InClass C gTwo (y false))
    (runs : ∀ v, Executes step w (x v) (y v)) :
    (∀ r, ¬ reversesOnOriginal C w r) ∧
    ∀ a r, (∀ v, Executes (imageStep C) a (project C (x v)) (project C (y v))) →
      ¬ reversesOnOriginal C a r :=
  ⟨fun r => incompatible sep merged w r (fun v => forwardImage C (runs v)),
    incompatible sep merged⟩

theorem redrawBoundary (hc : 1 ≤ C) (hr : Respects C) (b : Bool) {n : Fin 4} (h : ready n) :
    let x := fun v => room n (cutAt v)
    let p := fun v => prefixAt n (cutAt v)
    let y := fun v => advance true (x v)
    (∀ v, Complete C hr b (p v) (x v) ∧
      (held (context89 (x v).2 0) ↔ v = false) ∧
      Complete C hr b ((p v).append (once true)) (y v)) ∧
    project C (x true) ≠ project C (x false) ∧ project C (y true) = project C (y false) ∧
    (∀ r, ¬ reversesOnOriginal C (once true) r) ∧
    ∀ a r, (∀ v, Executes (imageStep C) a (project C (x v)) (project C (y v))) →
      ¬ reversesOnOriginal C a r := by
  intro x p y
  obtain ⟨sep,start,_,merged⟩ := oldInputs hc hr b h
  have fin : InClass C gTwo (y true) = InClass C gTwo (y false) :=
    agree_gives_same_profile C _ _ merged
  refine ⟨?_,mt sameObject.mp sep,sameObject.mpr fin,
    noRepresentative (x := x) (y := y) (w := once true) sep fin
      (fun v => (effects true (x v)).1)⟩
  intro v
  obtain ⟨d,l,_⟩ := physical hc hr b h (cutAt v)
  obtain ⟨_,grid,listed,_⟩ := effects true (x v)
  exact ⟨d,start v,paidWire (u := wiring true) d l (Reentry303.free true) ⟨grid,listed⟩⟩

end Seeker.Physical305
