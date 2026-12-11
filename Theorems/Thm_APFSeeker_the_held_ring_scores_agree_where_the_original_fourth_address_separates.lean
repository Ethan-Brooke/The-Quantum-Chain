/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_held_ring_scores_agree_where_the_original_fourth_address_separates
title: The held rings have equal scores on two original histories with different fourth-address guards
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 37 Supplement v0.17, Sib 356, original held rings and Seeker 119.
status: Original supplied world, named serving trial and either prescribed outward depth.
statement: The same held-number reading cannot select the fourth-address make on both histories. The successful history writes the native field answer and reads it back, serving the whole task and paying for all four addresses.
note: A source using the field as well as the held rings is outside the obstruction. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_named_fourth_address_write_and_read_keep_the_whole_original_task
import Definitions.Def_APFSib_K2ReadoutTwoEndedScoresOnTheRingWordsAWalkBackOfARunAndAStateAtANumber
import Definitions.Def_APFSeeker_TrialNineOneTheHomeAndReturnWordsAndTheWordsTheirProofsUse

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge)
open APFOne.TicksBeforePair (site)
open APFOccupant.AnyRings (numN tallyN)
open APFOccupant.RingWords (toCN)
open Seeker.Domain089 (family89)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (flatFinish sameWord)
open Seeker.Reuse116 (prefixWord finish)
open Seeker.Record119 (bit read)
open Seeker.Radius102 (test probeKey)
open Seeker.Price086 (bill86)
open Seeker.Return (satisfies)

namespace Seeker.Held120

/-- The two histories have literally the same modulator memory before the test. -/
theorem memoryAtProbe (b : Bool) (y : Room) :
    (finish b .onward y).2 = (finish b .recover y).2 := by
  cases b <;> rfl

/-- On the named trials the complete pre-test book and raw modulator memory both agree. -/
theorem sameKeptData (b : Bool) (m : Seeker.Contact.Memory) :
    Seeker.Lineage091.keptData91 (finish b .onward (flatFinish m)) =
      Seeker.Lineage091.keptData91 (finish b .recover (flatFinish m)) := by
  classical
  apply Prod.ext
  case snd => exact memoryAtProbe b (flatFinish m)
  cases b <;> change (flatFinish m).1.1 =
    Function.update (flatFinish m).1.1 (TiedGrid.pairRec (0,0) site false) true
  all_goals
    funext a
    by_cases eq : a = TiedGrid.pairRec (0,0) site false
    · subst a
      rw [Function.update_self]
      rfl
    · exact (Function.update_of_ne eq _ _).symm

/-- The two original ring readings use each route's actual trial memory. -/
theorem sameScore (b : Bool) (y : Room) (E : Matrix (Fin 2) (Fin 2) ℂ) :
    APFSib.K2Readout.state (toCN (numN (tallyN (family89 (finish b .onward y).2)))) E =
      APFSib.K2Readout.state (toCN (numN (tallyN (family89 (finish b .recover y).2)))) E := by
  rw [memoryAtProbe]

/-- The native make followed by its matching read records exactly the incoming positive field guard. -/
theorem recordedIff (q : V3) (y : Room) :
    (∃ z, Executes step ((test .first q).append (read q)) y z ∧ bit q z = true) ↔
      TwoWaysGrid.openSecondAt q true y.1.2 := by
  constructor
  · rintro ⟨z,go,_⟩
    obtain ⟨v,made,_⟩ := (executes_append step _ _ _ _).mp go
    exact ((Seeker.Record119.writeIff q y v).mp made).1
  · intro guard
    have made := (Seeker.Record119.writeIff q y (Seeker.Record119.written q y)).mpr ⟨guard,rfl⟩
    obtain ⟨entry,reread⟩ := Seeker.Record119.afterWrite q made
    exact ⟨_,(executes_append step _ _ _ _).mpr ⟨_,made,reread⟩,entry⟩

/-- No fixed effect and level of these two rings selects exactly the open guard on both routes. -/
theorem noHeldLevel {b : Bool} {y : Room} {q : V3}
    (yes : TwoWaysGrid.openSecondAt q true (finish b .onward y).1.2)
    (no : ¬ TwoWaysGrid.openSecondAt q true (finish b .recover y).1.2) :
    ∀ (E : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ),
      let level := fun r => APFSib.K2Readout.state
        (toCN (numN (tallyN (family89 (finish b r y).2)))) E = t
      ¬ ((level .onward ↔ TwoWaysGrid.openSecondAt q true (finish b .onward y).1.2) ∧
          (level .recover ↔ TwoWaysGrid.openSecondAt q true (finish b .recover y).1.2)) := by
  intro E t level both
  have atOnward := both.1.mpr yes
  have atRecover : level .recover := (sameScore b y E).symm.trans atOnward
  exact no (both.2.mp atRecover)

/-- Both routes start at the same original launch. Only onward makes and rereads the entry;
    every possible held-ring score agrees before the probe. The complete bill includes the service. -/
theorem named120 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (side b : Bool) (m : Seeker.Contact.Memory) :
    let x := FirstPairRecord.start site side m
    let y := flatFinish m
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧ Executes step sameWord.val.2 x y ∧ satisfies C hr y ∧
    (∀ r, Executes step (prefixWord b r) x (finish b r y) ∧
      InClass C gTwo x ⟨gTwo,prefixWord b r⟩ ∧ satisfies C hr (finish b r y) ∧
      charge (prefixWord b r) = keys ∧ ∀ ε, bill86 ε (prefixWord b r) = 3*ε) ∧
    ∃ q : V3, let k := probeKey .first q
      let p := ((prefixWord b .onward).append (test .first q)).append (read q)
      k ∉ keys ∧
      (∀ r, bit q (finish b r y) = false) ∧
      TwoWaysGrid.openSecondAt q true (finish b .onward y).1.2 ∧
      (¬ TwoWaysGrid.openSecondAt q true (finish b .recover y).1.2) ∧
      (∀ (E : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ),
        let level := fun r => APFSib.K2Readout.state
          (toCN (numN (tallyN (family89 (finish b r y).2)))) E = t
        ¬ ((level .onward ↔ TwoWaysGrid.openSecondAt q true (finish b .onward y).1.2) ∧
            (level .recover ↔ TwoWaysGrid.openSecondAt q true (finish b .recover y).1.2))) ∧
      charge p = insert k keys ∧ (∀ ε, bill86 ε p = 4*ε) ∧
      (InClass C gTwo x ⟨gTwo,p⟩ ↔ 4 ≤ cap C gTwo) ∧
      ∃ z, Executes step p x z ∧ bit q z = true ∧ Executes step (read q) z z ∧ satisfies C hr z ∧
        ∀ {u : Ctx} (w : Word Fr gTwo u), InClass C gTwo x ⟨u,p.append w⟩ ↔
          (∃ v, Executes step w z v) ∧ calibration gTwo (insert k keys ∪ charge w) ≤ cap C gTwo := by
  intro x y
  obtain ⟨present,member,ad,run,task,routes,q,_,fresh,blank,shut,_,paid,price,allowed,z,
      made,lit,reread,_,whole,served,_,tails⟩ := Seeker.Whole119.named119 C hc hr side b m
  have yes := ((Seeker.Record119.writeIff q _ z).mp made).1
  have no : ¬ TwoWaysGrid.openSecondAt q true (finish b .recover y).1.2 := by
    intro h
    exact shut ⟨_,(Seeker.Record119.writeIff q _ _).mpr ⟨h,rfl⟩⟩
  exact ⟨present,member,ad,run,task,routes,q,fresh,fun r => (blank r).1,yes,no,
    noHeldLevel yes no,paid,price,allowed,z,whole,lit,reread,served,@tails⟩

end Seeker.Held120
