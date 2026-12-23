/-
name: APFVoid_two_lane_records_kept_by_native_makes_and_the_three_original_keys_are_five_and_the_service_follows
title: Two lane records kept by native makes, and the three original keys, are five, and the service follows
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Four lanes, each with its own book. On the two filled ones a make and a reread run before the cross and change nothing.
 2. The four lane outputs put together are the mounted inlet's field.
 3. The kept set is the three original keys and two lane contacts: five, at five epsilon, for either sign.
note: The inlet is mounted from outside: its spatial connections are assumed, and an old native word cannot supply them (FiveTrials093). A conditional apparatus, not a new input. The switches and connections are taken to keep nothing. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_FourLanesWithTheirOwnBooksWhatTheyKeepAndTheLedgerWithTheOriginalKeys
import Theorems.Thm_APFVoid_with_the_mounted_inlet_the_original_writer_and_keeper_run_on_both_signs_and_the_bill_is_five_just_when_the_inlet_adds_two_keys
import Theorems.Thm_APFVoid_three_neighbour_exchanges_the_relay_and_the_same_three_back_make_the_mounted_inlet_whatever_stands_between
import Definitions.Def_APFVoid_WordsWithOneMountedInletAddedAndTheirKeptKeys
import Definitions.Def_APFVoid_TheCellsBetweenTheTwoPortsTheirExchangesAndTheRelayBesideTheNearPort

set_option autoImplicit false

namespace Astra.InletRecords093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField zeroJ)

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Ports093 (port93)

open Seeker.Derivation (sameWord)

open Astra.PortFlight093 Astra.PortDelivery093 Astra.PortSettings093

open Astra.InletRelay093 (Setting amplitude route)

open Astra.InletControl093 (stage panel setting command)

/-- Two native make-and-read guards on the actual filled lanes. Reading the
    incoming heading leaves its field unchanged because its second input is blank. -/
theorem rows (i : Fin 4) : Executes MarkWorld.step (sample i) (input seed i) (after seed i) := by
  have ran (j : Fin 4) (h : monitored j = true)
      (nz : MarkWorld.SideOpen true (input seed j).2)
      (one : MarkWorld.partOn true (input seed j).2 = (input seed j).2) :
      Executes MarkWorld.step (sample j) (input seed j) (after seed j) := by
    rw [sample,h]; simp only [if_true]
    refine ⟨_,⟨nz,rfl⟩,_,⟨?_,rfl⟩,_,⟨trivial,rfl⟩,?_⟩
    · change Function.update (input seed j).1 contact true contact = true
      exact Function.update_self ..
    · apply Prod.ext
      · funext k; by_cases e : k=contact
        · subst k; simp [after,h,contact,MarkWorld.act,MarkWorld.made,input]
        · change Function.update (fun _ : MarkWorld.Rc => false) contact true k =
            (monitored j && decide (k=contact))
          simp [h,e]
      · exact congrArg MarkWorld.relay one
  by_cases h : monitored i = true
  · apply ran i h
    · fin_cases i <;> simp_all [monitored,MarkWorld.SideOpen] <;> decide +kernel
    · fin_cases i <;> decide +kernel
  · have z : monitored i = false := Bool.eq_false_iff.mpr h
    rw [sample,z]; simp only [Bool.false_eq_true,if_false]
    exact ⟨_,⟨trivial,rfl⟩,Prod.ext (by funext k; simp [after,z,input,MarkWorld.act]) rfl⟩

theorem acts (s : Setting) (x : Room) :
    deliver s x (after x.1.2) = InletRelay093.drive s x := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext p q
  by_cases l : p=site ∧ q=port93 false
  · obtain ⟨rfl,rfl⟩ := l; cases s <;> rfl
  by_cases r : p=site ∧ q=port93 true
  · obtain ⟨rfl,rfl⟩ := r; cases s <;> rfl
  · cases s <;> simp [deliver,InletRelay093.drive,route,l,r]

theorem contacts : meters = {Sum.inr (1,contact),Sum.inr (2,contact)} := by decide +kernel

theorem five (w : Seeker.Trial150.LocalWord) (paid : charge w ⊆ keys) :
    (ledger w).card = 5 ∧ ∀ ε : NNReal, ε * ((ledger w).card : NNReal) = 5*ε := by
  have old : charge (w.append sameWord.val.2) = keys := by
    change charge (w.append Seeker.Coupling.trial) = _
    rw [OccupiedFlight.charge_append,Seeker.Coupling.cost.2.1,Finset.union_eq_right.mpr paid]
  have three := ServingMotion.exact_bill site
  change (keys.card : NNReal) = 3 at three
  have n : keys.card = 3 := by exact_mod_cast three
  have card : (ledger w).card = 5 := by
    rw [ledger,old,contacts]
    have dis : Disjoint (keys.map oldKey) ({Sum.inr (1,contact),Sum.inr (2,contact)} : Finset LedgerKey) := by
      rw [Finset.disjoint_left]; intro x hx
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
      simp [oldKey]
    rw [Finset.card_union_of_disjoint dis,Finset.card_map,n]
    decide +kernel
  exact ⟨card,fun ε => by rw [card]; norm_num; ring⟩

/-- For either signed run the circuit has a paid native setting prefix, four
    native crossing histories, two actually written contacts, and the original service.
    The routing and controlled return are assigned no separate records in this design. -/
theorem mounted (C : NNReal) (hr : Respects C) (m : Memory) :
    ∃ n : Fin 4, ∀ k : Fin 4, setting k ≠ .bypass →
      let w := (tune n).append (stage k)
      let y := panel k (tuned n (start m))
      let v := after y.1.2
      let z := deliver (command y) y v
      Executes step w (start m) y ∧ y.1.2 = seed ∧
      (∀ i,Executes MarkWorld.step (sample i) (input y.1.2 i) (v i)) ∧
      (∀ i,(v i).1 contact = monitored i) ∧
      z.1.2 = InletRelay093.goalField (setting k) ∧ writerAt 2 z.1.2 = FixedControls093.kept (amplitude (setting k)) ∧
      Executes step sameWord.val.2 z (finish z) ∧ Seeker.Return.satisfies C hr (finish z) ∧
      (ledger w).card = 5 ∧ (∀ ε : NNReal, ε * ((ledger w).card : NNReal) = 5*ε) := by
  obtain ⟨n,ok⟩ := InletControl093.controls m
  refine ⟨n,?_⟩; intro k on w y v z
  obtain ⟨go,paid,eq,cmd⟩ := ok k
  have grid : y.1.2 = seed := congrArg Prod.snd eq
  have field : z.1.2 = InletRelay093.goalField (setting k) := by
    change (deliver _ y (after y.1.2)).1.2 = _
    rw [acts]; change route _ y.1.2 = _
    rw [cmd,grid,InletRelay093.exactField]
  have value := (InletRelay093.reads (setting k)).2.2
  rw [InletRelay093.exactField,← field] at value
  have live : writerAt 2 z.1.2 ≠ zeroJ := by
    rw [value]; generalize setting k = s at on ⊢
    cases s <;> first | contradiction | decide +kernel
  have svc := service C hr z live
  refine ⟨go,grid,?_,?_,field,value,svc.1,svc.2,five w paid⟩
  · intro i; change Executes MarkWorld.step _ (input y.1.2 i) (after y.1.2 i)
    rw [grid]; exact rows i
  · intro i; simp [v,after]

end Astra.InletRecords093
