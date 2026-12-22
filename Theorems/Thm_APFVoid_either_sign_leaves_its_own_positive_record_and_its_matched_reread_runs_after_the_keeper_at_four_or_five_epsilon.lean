/-
name: APFVoid_either_sign_leaves_its_own_positive_record_and_its_matched_reread_runs_after_the_keeper_at_four_or_five_epsilon
title: Either sign leaves its own positive record, and its matched reread runs after the keeper, at four or five epsilon
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. With the first lane's book blank, agreement draws one address and opposition the other.
 2. After the original writer and keeper, the reread that matches the sign runs, and the other does not.
 3. The history with its matched reread keeps four addresses, or five with the other lane's early record.
note: The inlet is mounted from outside: its spatial connections are assumed, and an old native word cannot supply them (FiveTrials093). A conditional apparatus, not a new input. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheComparerOnABlankLaneTheMatchedRereadAndTheWholeKeptSet
import Theorems.Thm_APFVoid_the_record_of_opposition_made_before_the_writer_is_still_read_after_the_keeper_at_five_or_six_addresses
import Definitions.Def_APFVoid_TheComparerJoinedToTheInletsOwnLaneBookAndCarriedBesideTheService

set_option autoImplicit false

namespace Astra.TwoPortMarks093

open APFPaper1.Continuation APFPaper6 APFOne

open Seeker.Contact (Memory)

open Seeker.Dispatch (Room keys)

open Seeker.Derivation (sameWord)

open OccupiedFlight (charge charge_append)

open PortFlight093 (seed writerAt)

open PortDelivery093 (start finish)

open KeptSign093 (settingWord controlRoom)

open PortComparer093 (port arm back acquire split forkIn forkOut)

open RegisteredPorts093 (index mode restored restoredEq carry carrying)

open InletControl093 (command setting)

open InletRelay093 (goalField)

open InletRecords093 (input deliver sample after tag oldKey LedgerKey)

theorem prepared (keep : Bool) (i : Fin 4) :
    Executes MarkWorld.step (front keep i) (input seed i) (row keep seed i) ∧
    (row keep seed i).2=(after seed i).2 := by
  unfold front row; split
  · exact ⟨InletRecords093.rows i,rfl⟩
  · exact ⟨⟨_,⟨trivial,rfl⟩,rfl⟩,rfl⟩

theorem handoff (keep : Bool) (x : Room) (src : x.1.2=seed) :
    supply keep x = InletControl093.handoff x := by
  rw [show InletControl093.handoff x = deliver (command x) x (after x.1.2) from
    (InletRecords093.acts _ _).symm]
  have same (d : Bool) : InletRecords093.joined (row keep x.1.2) d = InletRecords093.joined (after x.1.2) d := by
    rw [src]; simp only [InletRecords093.joined,(prepared keep _).2]
  unfold supply deliver; simp only [same]

theorem blankBefore (keep : Bool) (x : Room) : (attached keep x).1=PortComparer093.blank := by
  cases keep <;> rfl

theorem guard (q : MarkWorld.St) (b : Bool) :
    (∃ t, Executes MarkWorld.step (acquire b) q t) ↔ MarkWorld.SideOpen b (split q).2 := by
  constructor
  · rintro ⟨z,_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨ok,_⟩,_⟩
    exact ok
  · exact fun ok => ⟨_,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨ok,rfl⟩,rfl⟩

theorem fires (keep b s : Bool) (x : Room) (src : (supply keep x).1.2=goalField (arm s)) :
    (∃ t,Executes MarkWorld.step (acquire b) (attached keep x) t) ↔ b=s := by
  rw [guard]
  change MarkWorld.SideOpen b (split (PortComparer093.feed (supply keep x).1.2)).2 ↔ _
  rw [src,(PortComparer093.values s).2.2]; cases b <;> cases s <;> unfold MarkWorld.SideOpen <;> decide +kernel

theorem told (keep b s : Bool) (x : Room) :
    (held s (attached keep x)).1 (0,b) = decide (b=s) := by
  change Function.update (attached keep x).1 (0,s) true (0,b) = _
  rw [blankBefore]; cases s <;> cases b <;> decide +kernel

theorem terminalRead (keep b s : Bool) (x endRoom : Room) :
    readAfter endRoom (held s (attached keep x)) b ↔ b=s := by
  constructor
  · rintro ⟨_,⟨ok,_⟩,_⟩
    change (held s (attached keep x)).1 (0,b)=true at ok
    simpa [told] using ok
  · rintro rfl
    exact ⟨_,⟨by change (held b (attached keep x)).1 (0,b)=true; simp [told],rfl⟩,rfl⟩

theorem bill (w : Word Fr gTwo gTwo) (keep s b : Bool) (paid : charge w ⊆ keys) :
    (full w keep s (PortComparer093.read b)).card =
      (if keep then 5 else 4) + (if b=s then 0 else 1) := by
  have old : charge (w.append sameWord.val.2) = keys := by
    change charge (w.append Seeker.Coupling.trial)=_
    rw [charge_append,Seeker.Coupling.cost.2.1,Finset.union_eq_right.mpr paid]
  rw [full,old,show keys = resource gTwo (pKeepTwo TicksBeforePair.site).val from rfl,
      ServingMotion.original_records]
  cases keep <;> cases s <;> cases b <;> decide +kernel

theorem results (m : Memory) (C : NNReal) (hr : Respects C) :
    ∃ n : Fin 4, ∀ keep s : Bool,
      let x := controlRoom m n (index s)
      let w := settingWord n (index s)
      let z := supply keep x
      let a := attached keep x
      let recd := held s a
      let r := restored z
      Executes step w (start m) x ∧
      (∀ i, Executes MarkWorld.step (front keep i) (input x.1.2 i) (row keep x.1.2 i)) ∧
      z.1.2=goalField (arm s) ∧ a.1=PortComparer093.blank ∧
      (∀ d, Executes MarkWorld.step (.single (.cross 0)) (forkIn (port z.1.2 d)) (forkOut (port z.1.2 d))) ∧
      (∀ b, (∃ t,Executes MarkWorld.step (acquire b) a t) ↔ b=s) ∧
      Executes MarkWorld.step (acquire s) a recd ∧ r=z ∧
      writerAt 2 r.1.2=FixedControls093.kept (if s then 4 else -4) ∧
      Executes carrying sameWord.val.2 (r,recd) (finish r,recd) ∧
      Seeker.Return.satisfies C hr (finish r) ∧
      ∀ b : Bool, recd.1 (0,b)=decide (b=s) ∧
        (readAfter (finish r) recd b ↔ b=s) ∧
        (full w keep s (PortComparer093.read b)).card =
          (if keep then 5 else 4) + (if b=s then 0 else 1) := by
  obtain ⟨n,cal⟩ := InletControl093.controls m
  refine ⟨n,?_⟩; intro keep s x w z a recd r
  obtain ⟨go,fee,g,tagged⟩ := cal (index s)
  have src : x.1.2=seed := congrArg Prod.snd g
  have val : z.1.2=goalField (arm s) := by
    change (supply keep x).1.2=_
    rw [handoff keep x src]
    change InletRelay093.route (command x) x.1.2=_
    rw [show command x=setting (index s) from tagged,mode,src,InletRelay093.exactField]
  have ok := (guard a s).1 ((fires keep s s x val).2 rfl)
  have write := (InletRelay093.reads (arm s)).2.2
  rw [InletRelay093.exactField,← val] at write
  have raw : writerAt 2 r.1.2=FixedControls093.kept (if s then 4 else -4) := by
    change writerAt 2 (restored z).1.2=_
    rw [restoredEq,write]; cases s <;> rfl
  have live : writerAt 2 r.1.2 ≠ TwoWaysGrid.zeroJ := by rw [raw]; cases s <;> decide +kernel
  have done := PortDelivery093.service C hr r live
  refine ⟨go,?_,val,blankBefore _ _,fun d => (PortComparer093.forks _).1,
    fun b => fires keep b s x val,?_,restoredEq _,raw,carry _ _ _ _ done.1,done.2,
    fun b => ⟨told _ _ _ _,terminalRead _ _ _ _ _,bill w keep s b fee⟩⟩
  · rw [src]; intro i; exact (prepared keep i).1
  · exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨ok,rfl⟩,rfl⟩

end Astra.TwoPortMarks093
