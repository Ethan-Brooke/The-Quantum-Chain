/-
name: APFVoid_the_record_of_opposition_made_before_the_writer_is_still_read_after_the_keeper_at_five_or_six_addresses
title: The record of opposition made before the writer is still read after the keeper, at five or six addresses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. The first lane's early record is reused; agreement adds no address and opposition adds one.
 2. The original writer and keeper follow with the full task, the meter book beside them.
 3. One fixed reread then runs just on opposition. The whole offer has five addresses with one early lane kept, six with both.
note: The inlet is mounted from outside: its spatial connections are assumed, and an old native word cannot supply them (FiveTrials093). A conditional apparatus, not a new input. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheComparerJoinedToTheInletsOwnLaneBookAndCarriedBesideTheService
import Theorems.Thm_APFVoid_two_native_crossings_and_a_bank_of_two_guarded_makes_record_whether_the_two_ports_agree_and_give_the_ports_back
import Definitions.Def_APFVoid_APortForkedByACrossingTheRegisterWhereTheTwoMeetAndTheTwoOfferedMakes

set_option autoImplicit false

namespace Astra.RegisteredPorts093

open APFPaper1.Continuation APFPaper6 APFOne

open Seeker.Contact (Memory)

open Seeker.Dispatch (Room keys)

open Seeker.Derivation (sameWord)

open OccupiedFlight (charge charge_append)

open PortFlight093 (seed writerAt)

open PortDelivery093 (start finish)

open KeptSign093 (settingWord controlRoom)

open InletControl093 (command setting)

open InletRelay093 (goalField)

open PortComparer093 (arm port feed forkOut forkIn back acquire mark read)

open InletRecords093 (input sample after deliver tag oldKey LedgerKey)

theorem mode (s : Bool) : setting (index s) = arm s := by cases s <;> rfl

theorem earlier (both : Bool) (i : Fin 4) :
    Executes MarkWorld.step (early both i) (input seed i) (lanes both seed i) ∧
    (lanes both seed i).2 = (after seed i).2 := by
  unfold early lanes
  split
  · exact ⟨⟨_,⟨trivial,rfl⟩,rfl⟩,rfl⟩
  · exact ⟨InletRecords093.rows i,rfl⟩

theorem firstBook (both : Bool) : (lanes both seed 1).1 = PortComparer093.inletBook := by cases both <;> rfl

theorem connectedEq (both : Bool) (x : Room) (src : x.1.2=seed) :
    connected both x = feed (signed both x).1.2 := by
  refine Prod.ext ?_ rfl
  change (lanes both x.1.2 1).1=PortComparer093.inletBook
  rw [src,firstBook]

theorem sameInlet (both : Bool) (x : Room) (g : x.1.2=seed) :
    signed both x = InletControl093.handoff x := by
  rw [show InletControl093.handoff x = deliver (command x) x (after x.1.2) from
    (InletRecords093.acts _ _).symm]
  have join (d : Bool) : InletRecords093.joined (lanes both x.1.2) d = InletRecords093.joined (after x.1.2) d := by
    rw [g]; simp only [InletRecords093.joined,(earlier both _).2]
  unfold signed deliver
  simp only [join]

theorem restoredEq (x : Room) : restored x = x := by
  unfold restored; rw [PortComparer093.returns]

theorem carry {g h : Ctx} (w : Word Fr g h) (x : St g) (y : St h) (m : MarkWorld.St)
    (r : Executes step w x y) : Executes carrying w (x,m) (y,m) := by
  induction w with
  | nil => change x=y at r; cases r; rfl
  | cons f w ih =>
    obtain ⟨t,one,rest⟩ := r
    exact ⟨(t,m),⟨one,rfl⟩,ih t y rest⟩

theorem sizes (w : Seeker.Trial150.LocalWord) (both s : Bool) (fee : charge w ⊆ keys) :
    (hist w both s).card = (if both then 5 else 4) + (if s then 0 else 1) ∧
    (offer w both s).card = (if both then 6 else 5) := by
  have old : charge (w.append sameWord.val.2) = keys := by
    change charge (w.append Seeker.Coupling.trial) = keys
    rw [charge_append,Seeker.Coupling.cost.2.1,Finset.union_eq_right.mpr fee]
  rw [offer,hist,old,show keys = resource gTwo (pKeepTwo TicksBeforePair.site).val from rfl,
      ServingMotion.original_records]
  cases both <;> cases s <;> decide +kernel

/-- Inputs and arms are bound to a common calibration; only portable signals from the actual
    port coordinates feed the comparer. Both guarded outcomes reach the original signed writer. -/
theorem trial (m : Memory) (C : NNReal) (hr : Respects C) :
    ∃ n : Fin 4, ∀ (both s : Bool),
      let k := index s
      let w := settingWord n k
      let x := controlRoom m n k
      let z := signed both x
      let out := restored z
      let tagRoom := mark s z.1.2
      Executes step w (start m) x ∧ x.1.2=seed ∧
      (∀ i, Executes MarkWorld.step (early both i) (input x.1.2 i) (lanes both x.1.2 i)) ∧
      (feed z.1.2).1 = (lanes both x.1.2 1).1 ∧
      z.1.2=goalField (arm s) ∧
      (∀ d, Executes MarkWorld.step (.single (.cross 0)) (forkIn (port z.1.2 d)) (forkOut (port z.1.2 d))) ∧
      (∀ b, (∃ t, Executes MarkWorld.step (acquire b) (connected both x) t) ↔ b=s) ∧
      Executes MarkWorld.step (acquire s) (connected both x) tagRoom ∧
      out=z ∧ writerAt 2 out.1.2=FixedControls093.kept (if s then 4 else -4) ∧
      Executes carrying sameWord.val.2 (out,tagRoom) (finish out,tagRoom) ∧
      Seeker.Return.satisfies C hr (finish out) ∧
      tagRoom.1 (0,false) = !s ∧
      ((∃ t,Executes MarkWorld.step (read false) (finish out,tagRoom).2 t) ↔ s=false) ∧
      (hist w both s).card = (if both then 5 else 4) + (if s then 0 else 1) ∧
      (offer w both s).card = (if both then 6 else 5) := by
  obtain ⟨n,cal⟩ := InletControl093.controls m
  refine ⟨n,?_⟩
  intro both s k w x z out tagRoom
  obtain ⟨ran,fee,grid,cmd⟩ := cal k
  have source : x.1.2=seed := congrArg Prod.snd grid
  have val : z.1.2=goalField (arm s) := by
    change (signed both x).1.2=_
    rw [sameInlet both x source]
    change InletRelay093.route (command x) x.1.2=_
    rw [show command x=setting k from cmd,show setting k=arm s from mode s,source,InletRelay093.exactField]
  have j := (InletRelay093.reads (arm s)).2.2
  rw [InletRelay093.exactField,← val] at j
  have output := restoredEq z
  have codes : writerAt 2 out.1.2=FixedControls093.kept (if s then 4 else -4) := by
    change writerAt 2 (restored z).1.2=_
    rw [output,j]; cases s <;> rfl
  have nz : writerAt 2 out.1.2 ≠ TwoWaysGrid.zeroJ := by rw [codes]; cases s <;> decide +kernel
  have done := PortDelivery093.service C hr out nz
  refine ⟨ran,source,?_,?_,val,fun d => (PortComparer093.forks _).1,?_,
    ?_,output,codes,carry _ _ _ _ done.1,done.2,
    PortComparer093.bit s z.1.2,PortComparer093.reads s z.1.2,sizes w both s fee⟩
  · rw [source]; intro i; exact (earlier both i).1
  · rw [source]; exact (firstBook both).symm
  · intro b; rw [connectedEq both x source]
    change (∃ t, Executes MarkWorld.step _ (feed z.1.2) t) ↔ _
    rw [val]; exact PortComparer093.classified b s
  · rw [connectedEq both x source]
    exact PortComparer093.runs s _ val

end Astra.RegisteredPorts093
