/-
name: APFVoid_two_four_key_preparations_on_file_reach_the_writer_with_the_reference_changed_and_the_second_port_empty
title: Two four-key preparations on file reach the writer with the reference changed and the second port empty
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Seeker 128's two preparations run from the 093 start and the original writer and keeper follow, at four epsilon.
 2. In both the second port is empty and the home reference is changed before the service.
 3. The whole word is allowed exactly at a capacity of at least four.
note: So a four-key service by itself does not say where its write came from. The 093 trial as supplied: its fields, its joint grammar and its original service. A calibrated instrument, and no input is replaced. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_SeekersTwoPreparationsReplayedFromTheStartOfWriter093
import Theorems.Thm_APFVoid_with_the_second_packet_left_out_the_writers_guard_fails_and_with_the_reference_changed_both_signs_are_written_at_three_epsilon
import Definitions.Def_APFVoid_TheKeptJointOfWriter093AndTheEarlyHomeWriteAsAControl

set_option autoImplicit false

set_option cbv.warning false

namespace Astra.FourReplay093

open APFOne APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3

open APFOne.TicksBeforePair (site)

open TwoWaysGrid (zeroJ)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Ports093 (port93)

open Seeker.Derivation (sameWord)

open Seeker

open Astra.PortFlight093 Astra.PortDelivery093

private theorem firstOpen (m : Memory) : runs Pre128.make (act Pre128.t0 (start m)) := by
  change TwoWaysGrid.openFirstAt Pre128.site1 true _
  refine ⟨site,?_⟩
  change (TwoWaysGrid.tickFirst 1 seed Pre128.site1 site).1 ≠ ⟨0,0,0,0⟩
  decide_cbv

private theorem secondOpen (m : Memory) :
    runs Match128.make (act Match128.t0 (Match128.six (start m))) := by
  change TwoWaysGrid.openSecondAt Match128.source true _
  refine ⟨site,Or.inl ?_⟩
  change MarkWorld.SideOpen true ((TwoWaysGrid.tickSecond 1 (flight 2 seed)) site Match128.source).1
  unfold MarkWorld.SideOpen
  decide_cbv

theorem runsPrefix (first : Bool) (m : Memory) : Executes step (prepWord first) (start m) (cut first m) := by
  cases first
  · apply (executes_append step Match128.firstSix Match128.lastSix _ _).2
    refine ⟨Match128.six (start m),Seeker.Run128.sixRun (start m),?_⟩
    exact ⟨_,⟨trivial,rfl⟩,_,⟨secondOpen m,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
      _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  · exact ⟨_,⟨trivial,rfl⟩,_,⟨firstOpen m,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
      _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

private theorem firstMaskEq :
    TwoWaysGrid.madeFirstF Pre128.site1 true (TwoWaysGrid.tickFirst 1 seed) = plusMask := by
  funext p q
  by_cases hp : p=Pre128.site1
  · subst p
    by_cases hh : q=site
    · subst q; decide_cbv
    by_cases hl : q=port93 false
    · subst q; decide_cbv
    have clearCol (v : V3) : seed v q = zeroJ := noHiddenPacket _ _ (by simp [hh,hl])
    simp [TwoWaysGrid.madeFirstF,TwoWaysGrid.tickFirst,TwoWaysGrid.swapJ,TwoWays.gainFirst,
      MarkGrid.tickField,MarkWorld.relay,clearCol,plusMask,hh,hl,zeroJ]
  · simp [TwoWaysGrid.madeFirstF,plusMask,hp]

private theorem tickZero {p : V3} {F : TwoWaysGrid.JField} (h : ∀ q,F p q = zeroJ)
    (k : Fin 3) (q : V3) : TwoWaysGrid.tickSecond k F p q = zeroJ := by
  simp [TwoWaysGrid.tickSecond,MarkGrid.tickField,MarkWorld.relay,h,zeroJ]

private theorem secondMaskEq :
    TwoWaysGrid.madeSecondF Match128.source true (TwoWaysGrid.tickSecond 1 (flight 2 seed)) = nextMask := by
  funext p q
  by_cases hq : q=Match128.source
  · subst q
    by_cases hp : p=site
    · subst p; decide_cbv
    have h0 (v : V3) : seed p v = zeroJ := noHiddenPacket _ _ (by simp [hp])
    have z := tickZero (tickZero (tickZero (tickZero (tickZero (tickZero (tickZero h0 1) 2) 0) 1) 2) 0) 1 Match128.source
    change (TwoWaysGrid.tickSecond 1 (flight 2 seed)) p Match128.source = zeroJ at z
    simp [TwoWaysGrid.madeSecondF,nextMask,TwoWaysGrid.onlyAtJ,hp,z,TwoWays.gainSecond,MarkWorld.partOn,zeroJ]
  · simp [TwoWaysGrid.madeSecondF,nextMask,TwoWaysGrid.onlyAtJ,hq]

private theorem firstTick0 (s : Room) :
    (act Pre128.t0 s).1.2 = TwoWaysGrid.tickFirst 1 s.1.2 := rfl

private theorem firstTick1 (s : St Pre128.c1) :
    (act Pre128.t1 s).1.2 = TwoWaysGrid.tickFirst 2 s.1.2 := rfl

private theorem firstTick2 (s : St Pre128.c2) :
    (act Pre128.t2 s).1.2 = TwoWaysGrid.tickFirst 0 s.1.2 := rfl

private theorem firstMake (s : St Pre128.c1) :
    (act Pre128.make s).1.2 = TwoWaysGrid.madeFirstF Pre128.site1 true s.1.2 := rfl

private theorem firstField (s : Room) :
    (FieldContinuation.terminal Pre128.preword s).1.2 =
    lastFive TwoWaysGrid.tickFirst
      (TwoWaysGrid.madeFirstF Pre128.site1 true (TwoWaysGrid.tickFirst 1 s.1.2)) := by
  simp only [Pre128.preword,Word.single,FieldContinuation.terminal,id_eq,lastFive,
    firstTick2,firstTick1,firstTick0,firstMake]

private theorem secondField (s : Room) :
    (FieldContinuation.terminal Match128.preword s).1.2 =
    lastFive TwoWaysGrid.tickSecond
      (TwoWaysGrid.madeSecondF Match128.source true (TwoWaysGrid.tickSecond 1 (flight 2 s.1.2))) := rfl

private theorem readingFirst : readings true (lastFive TwoWaysGrid.tickFirst plusMask) := by
  unfold readings
  decide_cbv

private theorem readingSecond : readings false (lastFive TwoWaysGrid.tickSecond nextMask) := by
  unfold readings
  decide_cbv

theorem measured (first : Bool) (m : Memory) :
    let F := (cut first m).1.2
    F site (port93 true) = zeroJ ∧ F site site ≠ FirstPairRecord.rawJoint false ∧
    writerAt 2 F = returned first := by
  change readings first (cut first m).1.2
  have grid : (start m).1.2 = seed := rfl
  cases first
  · unfold cut
    rw [show prepWord false = Match128.preword from rfl,secondField,grid,secondMaskEq]
    exact readingSecond
  · unfold cut
    rw [show prepWord true = Pre128.preword from rfl,firstField,grid,firstMaskEq]
    exact readingFirst

theorem size (first : Bool) : calibration gTwo (charge (serviceWord first)) = 4 := by
  cases first
  · exact Seeker.Run128.sizeAll
  · have old := ServingMotion.exact_bill site
    have cost : charge (serviceWord true) = {Pre128.key} ∪ keys := by
      change charge (Pre128.preword.append Seeker.Coupling.trial) = _
      rw [charge_append,Seeker.Coupling.cost.2.1]
      have pre : charge Pre128.preword = {Pre128.key} := by
        simp [Pre128.preword,Pre128.t0,Pre128.t1,Pre128.t2,Pre128.make,Word.single,charge,
          keptByFragments,keptFrag,TiedGrid.kf,Pre128.key,inlE]
      rw [pre]
    have fresh : Pre128.key ∉ keys := by
      rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
      simp [Pre128.key,inlE,inrE,TiedGrid.wayRec,TiedGrid.pairRec]
    rw [cost,Finset.singleton_union]
    change ((insert Pre128.key keys).card : NNReal) = 4
    change (keys.card : NNReal) = 3 at old
    rw [Finset.card_insert_of_notMem fresh,Nat.cast_add,old]
    norm_num

theorem served (C : NNReal) (hr : Respects C) (first : Bool) (m : Memory) :
    let w := serviceWord first
    let t := cut first m
    Executes step w (start m) (finish t) ∧ Seeker.Return.satisfies C hr (finish t) ∧
    (∀ ε, Seeker.Price086.bill86 ε w = 4*ε) ∧
    (InClass C gTwo (start m) ⟨gTwo,w⟩ ↔ 4 ≤ cap C gTwo) := by
  have live : writerAt 2 (cut first m).1.2 ≠ zeroJ := by
    rw [(measured first m).2.2]; cases first <;> decide +kernel
  have svc := service C hr _ live
  have both : Executes step (serviceWord first) (start m) (finish (cut first m)) :=
    (executes_append step _ _ _ _).2 ⟨_,runsPrefix first m,svc.1⟩
  refine ⟨both,svc.2,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge (serviceWord first)) = _
    rw [size,mul_comm]
  · change ((∃ y,Executes step (serviceWord first) (start m) y) ∧
      calibration gTwo (charge (serviceWord first)) ≤ _) ↔ _
    rw [size]; exact and_iff_right ⟨_,both⟩

end Astra.FourReplay093
