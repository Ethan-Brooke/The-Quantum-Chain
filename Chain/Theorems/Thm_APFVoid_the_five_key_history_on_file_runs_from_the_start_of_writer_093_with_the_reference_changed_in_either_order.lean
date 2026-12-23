/-
name: APFVoid_the_five_key_history_on_file_runs_from_the_start_of_writer_093_with_the_reference_changed_in_either_order
title: The five-key history on file runs from the start of writer 093 with the reference changed, in either order
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Seeker 128's five-key history, with its last make and reread after the service or before it, runs from the 093 start, keeps
    the task and costs five epsilon.
 2. In both the second port is empty and the reference changed as the service begins. What the writer keeps differs.
note: The 093 trial as supplied: its fields, its joint grammar and its original service. A calibrated instrument, and no input is replaced. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_SeekersFiveKeyHistoryWithItsLastMakeAfterOrBeforeTheService
import Theorems.Thm_APFVoid_two_four_key_preparations_on_file_reach_the_writer_with_the_reference_changed_and_the_second_port_empty
import Definitions.Def_APFVoid_SeekersTwoPreparationsReplayedFromTheStartOfWriter093

set_option autoImplicit false

namespace Astra.FiveReplay093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField tickSecond zeroJ madeFirstF)

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Contact (Memory)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord)

open Seeker.Derivation (sameWord)

open Seeker.Ports093 (port93)

open Astra.PortFlight093 Astra.PortDelivery093

open Astra.FourReplay093 (cut prepWord serviceWord returned measured)

private theorem commute (k : Fin 3) (F : JField) : tickSecond k (mask F) = mask (tickSecond k F) := by
  funext p q; by_cases hp : p=site <;>
    simp [mask,tickSecond,madeFirstF,TwoWays.gainFirst,zeroJ,hp,MarkGrid.tickField,MarkWorld.relay]

private theorem readMask (F : JField) : writerAt 2 (mask F) = TwoWays.gainFirst true (writerAt 2 F) := by
  change TwoWaysGrid.gainPair false
    (tickSecond 0 (tickSecond 2 (tickSecond 1 (tickSecond 0 (tickSecond 2 (tickSecond 1 (mask F)))))) site site) = _
  simp only [commute]
  rfl

private theorem gate (m : Memory) : TwoWaysGrid.openFirstAt site true (cut false m).1.2 := by
  classical
  by_contra h
  let F := (cut false m).1.2
  have empty : mask F = fun _ _ => zeroJ := by
    funext p q; by_cases hp : p=site
    · subst p
      have z : (F site q).1 = ⟨0,0,0,0⟩ := by
        by_contra nz
        exact h ⟨q,nz⟩
      simp [mask,madeFirstF,TwoWays.gainFirst,zeroJ,z]
    · simp [mask,madeFirstF,hp]
  have val : writerAt 2 (mask F) = kept := (readMask F).trans (congrArg (TwoWays.gainFirst true) (measured false m).2.2)
  rw [empty] at val
  exact absurd val (by decide +kernel)

private theorem changes (x : Room) : (select x).1.2 site site ≠ FirstPairRecord.rawJoint false := by
  intro eq
  have z := congrArg (fun j : TwoWays.Joint2 => j.2.r) eq
  change (0:ℤ) = -1 at z
  omega

private theorem priceOld : calibration gTwo (charge oldWord) = 5 := by
  have four := Seeker.Run128.sizeAll
  rw [Seeker.Run128.chargeAll] at four
  change ((insert Seeker.Match128.key keys).card : NNReal) = 4 at four
  change calibration gTwo (charge (Seeker.Match128.word.append (Seeker.Close124.close site true))) = _
  rw [Seeker.Measure128.chargeFive]
  change ((insert _ (insert _ keys)).card : NNReal) = 5
  rw [Finset.card_insert_of_notMem Seeker.Measure128.distinct,Nat.cast_add,four]
  norm_num

private theorem priceNew : charge newWord = charge oldWord := by
  have exchange (a b c : LocalWord) :
      charge ((a.append b).append c) = charge ((a.append c).append b) := by
    rw [charge_append (a.append b) c,charge_append (a.append c) b,
      charge_append a b,charge_append a c]
    ac_rfl
  exact exchange (prepWord false) close sameWord.val.2

theorem replay (C : NNReal) (hr : Respects C) (m : Memory) :
    let t := cut false m
    let z := finish t
    Executes step oldWord (start m) (select z) ∧ Seeker.Return.satisfies C hr (select z) ∧
    t.1.2 site (port93 true) = zeroJ ∧ t.1.2 site site ≠ FirstPairRecord.rawJoint false ∧
    writerAt 2 t.1.2 = returned false ∧ (select z).1.2 site site = kept ∧
    (∀ ε, Seeker.Price086.bill86 ε oldWord = 5*ε) ∧
    (InClass C gTwo (start m) ⟨gTwo,oldWord⟩ ↔ 5 ≤ cap C gTwo) := by
  intro t z
  have done := FourReplay093.served C hr false m
  have home : z.1.2 site site = returned false := (measured false m).2.2
  have openSide : TwoWaysGrid.openFirstAt site true z.1.2 := by
    refine ⟨site,?_⟩
    rw [home]; change (returned false).1 ≠ ⟨0,0,0,0⟩; decide +kernel
  have ran := (executes_append step _ _ _ _).2 ⟨_,done.1,Seeker.Close124.run _ _ _ openSide⟩
  have value : (select z).1.2 site site = kept := by
    change TwoWays.gainFirst true (z.1.2 site site) = _
    rw [home]; rfl
  refine ⟨ran,Seeker.Close124.served C hr _ _ _ done.2.1,(measured false m).1,
    (measured false m).2.1,(measured false m).2.2,value,?_,?_⟩
  · intro ε; change ε * calibration gTwo (charge oldWord) = _; rw [priceOld,mul_comm]
  · change ((∃ y,Executes step oldWord (start m) y) ∧ calibration gTwo (charge oldWord) ≤ _) ↔ _
    rw [priceOld]; exact and_iff_right ⟨_,ran⟩

theorem beforeService (C : NNReal) (hr : Respects C) (m : Memory) :
    let t := select (cut false m)
    Executes step newWord (start m) (finish t) ∧ Seeker.Return.satisfies C hr (finish t) ∧
    t.1.2 site (port93 true) = zeroJ ∧ t.1.2 site site ≠ FirstPairRecord.rawJoint false ∧
    writerAt 2 t.1.2 = kept ∧ (∀ ε, Seeker.Price086.bill86 ε newWord = 5*ε) ∧
    (InClass C gTwo (start m) ⟨gTwo,newWord⟩ ↔ 5 ≤ cap C gTwo) := by
  intro t
  have value := (readMask (cut false m).1.2).trans (congrArg (TwoWays.gainFirst true) (measured false m).2.2)
  change writerAt 2 t.1.2 = kept at value
  have live : writerAt 2 t.1.2 ≠ zeroJ := by rw [value]; decide +kernel
  have svc := service C hr t live
  have pre := (executes_append step _ _ _ _).2 ⟨_,FourReplay093.runsPrefix false m,Seeker.Close124.run _ _ _ (gate m)⟩
  have ran := (executes_append step _ _ _ _).2 ⟨_,pre,svc.1⟩
  have port : t.1.2 site (port93 true) = zeroJ := by
    change TwoWays.gainFirst true ((cut false m).1.2 site (port93 true)) = _
    rw [(measured false m).1]; rfl
  refine ⟨ran,svc.2,port,changes _,value,?_,?_⟩
  · intro ε; change ε * calibration gTwo (charge newWord) = _; rw [priceNew,priceOld,mul_comm]
  · change ((∃ y,Executes step newWord (start m) y) ∧ calibration gTwo (charge newWord) ≤ _) ↔ _
    rw [priceNew,priceOld]; exact and_iff_right ⟨_,ran⟩

end Astra.FiveReplay093
