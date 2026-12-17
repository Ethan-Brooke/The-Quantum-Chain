/-
APF Foundation Ledger — private research, Seeker 223
name: APFSeeker_a_home_guard_and_both_compensations_reuse_the_registered_keys
title: The same way entry permits both compensations with exactly the same three keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, 146 registration, 222 sign test, TwoG and JointSheets.
statement: The same way entry permits both compensations with exactly the same three keys. The compensation is a chosen word.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TwoRegisteredHomesAndAChosenCompensatedTurn

set_option autoImplicit false

namespace Seeker.Homes223

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFMark.Inside (twoModulators sideAt)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (pairF JField)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (whereAt endpoint spent)
open Seeker.Knock132 (afterMem nativeWord after)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFSib.JointSheets

theorem three (k : Fin 2) (s : Room) :
    Executes step (restore k) s (after k (after k (after k s))) := by
  apply (executes_append step _ _ _ _).mpr
  refine ⟨_,?_,Knock132.nativeRuns k _⟩
  exact (executes_append step _ _ _ _).mpr
    ⟨_,Knock132.nativeRuns k _,Knock132.nativeRuns k _⟩

theorem kickRuns (a tag : Bool) (s : Room) (bit : s.1.1 (Split146.key a) = true) :
    Executes step (kick a tag) s (turned tag s) := by
  let z : Room := ((s.1.1,turnField s.1.2),both s.2)
  exact ⟨s,⟨bit,rfl⟩,z,⟨trivial,rfl⟩,three (spectator tag) z⟩

theorem guard (a tag : Bool) (s : Room) :
    (∃ z, Executes step (kick a tag) s z) ↔ s.1.1 (Split146.key a) = true := by
  constructor
  · rintro ⟨_,_,h,_⟩
    exact h.1
  · exact fun h => ⟨_,kickRuns a tag s h⟩

theorem registered (a tag : Bool) (m : Memory) :
    Executes step (kick a tag) (ready (endpoint m)) (turned tag (ready (endpoint m))) :=
  kickRuns a tag _ ((Split146.wayEntry m a true (whereAt a)).mpr ⟨rfl,rfl⟩)

theorem isolated (a tag : Bool) :
    Executes step (kick a tag) (SourceJoin146.start a) (localEnd a tag) :=
  kickRuns a tag _ ((SourceCut146.ownGuards (whereAt a) (whereAt a) a a).2 ⟨rfl,rfl⟩).1

theorem cost (a tag : Bool) :
    charge (kick a tag) = insert (Split146.packetKey a) {inrE gTwo 0,inrE gTwo 1} := by
  have one (k : Fin 2) : charge (nativeWord k) = {inrE gTwo k} := by
    exact Knock132.nativeCharge k
  have h : keptFrag gTwo gTwo gTwo (Split146.check a) = {Split146.packetKey a} := by
    simp [Split146.check,keptFrag,TiedGrid.kf,inlE,Split146.packetKey,Split146.key]
  change keptFrag gTwo _ _ (Split146.check a) ∪
    (keptFrag gTwo _ _ (.knockBoth (0,0)) ∪ charge (restore (spectator tag))) = _
  rw [h,APFMark.KeptOfTwo.the_coupled_step_keeps_exactly_the_two_marks_records,
    restore,charge_append,charge_append,one]
  rw [Finset.singleton_union]
  congr 1
  cases tag <;> decide

theorem oldKeys : keys ⊆ spent := by
  intro k hk
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk))

theorem covered (a tag : Bool) : charge (kick a tag) ⊆ spent := by
  rw [cost]
  intro k hk
  rcases Finset.mem_insert.mp hk with h | h
  · subst k
    cases a <;> simp [spent]
  · apply oldKeys
    rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    exact Finset.mem_union_right _ (by
      rcases Finset.mem_insert.mp h with h | h
      · exact Finset.mem_map.mpr ⟨0,Finset.mem_univ _,h.symm⟩
      · exact Finset.mem_map.mpr ⟨1,Finset.mem_univ _,(Finset.mem_singleton.mp h).symm⟩)

end Seeker.Homes223
