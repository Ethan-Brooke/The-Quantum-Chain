/-
APF Foundation Ledger — research row (carried by the builder, 2026-12-21; not gated, not an installed count change)
name: APFVoid_exactly_one_of_eight_offers_runs_from_the_one_packet_field_and_the_held_phase_reaches_the_second_port_and_the_writer_at_three_epsilon
title: Exactly one of eight offers runs from the one-packet field, and the held phase reaches the second port and the writer at three epsilon
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; carried on the
 author's "Yes - proceed as advised" of 15:00. Definitions and theorems stand in separate files, and the raised
 compute limits, not needed, are dropped; no statement is changed.
status: PROVED (standard axioms).
statement: in words, for any marks at the start and any capacity that respects the original grammar.
 1. The starting field holds nothing besides the reference and the first packet.
 2. Of the eight offers, two rings knocked by four questions, exactly one runs: ring one, at the phase the marks hold.
 3. On that run the second port and the writer hold the measured readings turned by the phase, the original service
    runs, the full task holds, and the whole bill is three epsilon. Later offers are judged after that history.
 4. With b the displayed second member, the port reads (6-10i)b, the packet's own part (12-12i)b, the writer (4+4i)b.
note: Scope, as Void states it: a calibrated instrument with a chosen word. A second packet added at port two with the
 reference held fixed is a separate obligation, and no need for a shared turn follows. P10 is unchanged.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheHeldModulatorSentThroughTheSecondPortOfWriter093ItsFlightItsGateItsWordsAndItsMeasuredReadings
import Theorems.Thm_APFVoid_a_common_turn_carries_through_the_flight_to_the_writer_the_four_codes_differ_and_with_the_guard_dropped_the_writer_still_writes
import Theorems.Thm_APFVoid_a_copied_ring_and_one_knock_open_or_close_the_relay_gate_and_exactly_one_of_four_fixed_questions_answers_yes_on_the_original_two_keys

set_option autoImplicit false

namespace Astra.PortDelivery093

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFPaper6.TwoWays (Joint2)

open APFPaper6.TwoWaysGrid (JField gainPair zeroJ)

open APFOne.TicksBeforePair (site)

open APFOne.LoadedInlet (fly)

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.TurnWriter (knock writer writeServe)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Trial150 (LocalWord)

open Seeker.Lineage091 (atSix91 sixRuns91)

open Seeker.Ports093 (port93)

open Seeker.Derivation (sameWord)

open Seeker.Relay196 (bank present)

open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

open Astra.PortFlight093 Astra.PortGate093

theorem noHiddenPacket (p q : V3) (off : ¬ (p = site ∧ (q = site ∨ q = port93 false))) :
    seed p q = zeroJ := by
  have home : ¬ (p = site ∧ q = site) := fun h => off ⟨h.1,Or.inl h.2⟩
  have left : ¬ (p = site ∧ q = port93 false) := fun h => off ⟨h.1,Or.inr h.2⟩
  have apart : port93 true ≠ port93 false := by decide
  have away : port93 true ≠ site := by decide
  by_cases right : p = site ∧ q = port93 true <;>
    simp [seed,signal,packet,Seeker.Coupling.source,APFOne.WriterBoundary.addField,
      TwoWaysGrid.onlyAtJ,home,left,right,CornerScalar.field,CornerScalar.joint,
      CornerScalar.num,TwoWays.cmul,TwoWays.singlet,TwoWays.jadd,nadd,zeroJ,apart,away]

private theorem displayCost : charge present ⊆ keys := by
  rw [Seeker.Relay196.present,Seeker.Relay196.storeWord,charge_append,charge_append,charge_append]
  exact Finset.union_subset (Finset.union_subset (Finset.union_subset (Seeker.Knock132.nativeCost 1)
    (Seeker.Relay196.sendCost _)) (Seeker.Relay196.sendCost _)) (Seeker.Relay196.sendCost _)

theorem prefixRun {s : Room} {side : Fin 2} {p : Fin 4}
    (prep : Executes step (prepare side) s (ready side s))
    (test : flag (question p) (bank (ready side s)) = true) :
    Executes step (prefixWord side p) s (portRoom side p s) := by
  apply (executes_append step _ _ _ _).2
  refine ⟨_,?_,(spin _ _).1⟩
  apply (executes_append step _ _ _ _).2
  refine ⟨_,?_,lapRun101 4 _⟩
  apply (executes_append step _ _ _ _).2
  exact ⟨_,(executes_append step _ _ _ _).2 ⟨_,prep,Seeker.Relay196.presentRuns _⟩,
    (inspectIff _ _ _).2 ⟨test,rfl⟩⟩

theorem requiresTest {s : Room} {side : Fin 2} {p : Fin 4}
    (prep : Executes step (prepare side) s (ready side s)) {y : Room}
    (go : Executes step (whole side p) s y) : flag (question p) (bank (ready side s)) = true := by
  obtain ⟨_,pr,_⟩ := (executes_append step _ _ _ _).1 go
  obtain ⟨_,dl,_⟩ := (executes_append step _ _ _ _).1 pr
  obtain ⟨_,gt,_⟩ := (executes_append step _ _ _ _).1 dl
  obtain ⟨r,disp,check⟩ := (executes_append step _ _ _ _).1 gt
  have actual := (executes_append step _ _ _ _).2 ⟨_,prep,Seeker.Relay196.presentRuns _⟩
  have eq : r = bank (ready side s) :=
    (Seeker.Pair083.reached83 _ disp).symm.trans (Seeker.Pair083.reached83 _ actual)
  exact eq ▸ ((inspectIff _ _ _).1 check).1

theorem wholeKeys {s : Room} {side : Fin 2} (p : Fin 4) (fee : charge (prepare side) ⊆ keys) :
    charge (whole side p) = keys := by
  have sub : charge (prefixWord side p) ⊆ keys := by
    rw [prefixWord,charge_append,charge_append,charge_append,charge_append,lapCharge101,Finset.union_empty]
    exact Finset.union_subset (Finset.union_subset (Finset.union_subset fee displayCost) (inspectCost _))
      (spin p.val s).2.1
  change charge ((prefixWord side p).append Seeker.Coupling.trial) = keys
  rw [charge_append,Seeker.Coupling.cost.2.1,Finset.union_eq_right.mpr sub]

private theorem flagField (k : Fin 4) (t : Room) : (flagged k t).1.2 = t.1.2 := rfl

private theorem lapField (t : Room) : (room101 4 t).1.2 = flight 4 t.1.2 := rfl

private theorem bankField (t : Room) : (bank t).1.2 = t.1.2 :=
  congrArg Prod.snd (Seeker.Drive197.bankGrid t)

private theorem chartAt (p : Fin 4) (t : Room) :
    (spun p.val (room101 4 (flagged p (bank t)))).1.2 = turnField^[p.val] (flight 4 t.1.2) :=
  ((spin _ _).2.2).trans (congrArg (turnField^[p.val]) ((lapField _).trans
    (congrArg (flight 4) ((flagField _ _).trans (bankField t)))))

private theorem chartGrid {s : Room} {side : Fin 2} (p : Fin 4) (g : (ready side s).1 = s.1) :
    (portRoom side p s).1.2 = turnField^[p.val] (flight 4 s.1.2) :=
  (chartAt p (ready side s)).trans
    (congrArg (fun F => turnField^[p.val] (flight 4 F)) (congrArg Prod.snd g))

theorem carried (m : Memory) (side : Fin 2) (p : Fin 4) (g : (ready side (start m)).1 = (start m).1) :
    let t := portRoom side p (start m)
    t.1.2 site (port93 true) = turnJ^[p.val] measuredPort ∧
    writerAt 2 t.1.2 = turnJ^[p.val] measuredWrite := by
  dsimp only
  rw [chartGrid p g,evalTurn,filterTurn]
  exact ⟨congrArg (turnJ^[p.val]) delayedPort,congrArg (turnJ^[p.val]) delayedWriter⟩

/-- A phase-independent calibration from the actual second displayed upper amplitude to the
    second port and the retained write. Cross multiplication keeps the proof over integers. -/
theorem calibrationLaw (p : Fin 4) :
    let second := fun q : Fin 4 => APFSib.Undoing.splitB (Seeker.Frame194.vector (q+1,q))
    let base := ((second 0).r,(second 0).x)
    let tag := ((second p).r,(second p).x)
    let read := fun j : Joint2 => (j.1.y,j.1.z)
    complexProduct base (read (turnJ^[p.val] measuredPort)) = complexProduct tag (read measuredPort) ∧
    complexProduct base (read (turnJ^[p.val] measuredWrite)) = complexProduct tag (read measuredWrite) ∧
    base ≠ (0,0) := by fin_cases p <;> decide +kernel

theorem gains (p : Fin 4) :
    let b := APFSib.Undoing.splitB (Seeker.Frame194.vector (p+1,p))
    let tag := (b.r,b.x)
    let read := fun j : Joint2 => (j.1.y,j.1.z)
    read (turnJ^[p.val] measuredPort) = complexProduct (6,-10) tag ∧
    read (turnJ^[p.val] measuredWrite) = complexProduct (4,4) tag ∧
    read (turnJ^[p.val] (rightAt 4 signal)) = complexProduct (12,-12) tag := by
  dsimp only
  rw [signalPort]
  fin_cases p <;> decide +kernel

private theorem writtenHome (s : Room) : (written s).1.2 site site = writerAt 2 s.1.2 := by
  change (if site = site ∧ site = site then writerAt 2 _ else zeroJ) = _
  rw [if_pos (And.intro rfl rfl)]

theorem future (C : NNReal) {x z : Room} {w : LocalWord} (go : Executes step w x z)
    (fee : charge w = keys) {g : Ctx} (u : Word Fr gTwo g) :
    InClass C gTwo x ⟨g,w.append u⟩ ↔
      (∃ v, Executes step u z v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo := by
  rw [← fee]
  exact Seeker.Close124.fitsAfter C w go u

/-- One and only one of the four fixed offers is enabled on the reinforcing preparation.
    The comparison knocking the other ring is rejected by the identical bank of offers. -/
theorem receiver (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    ∃ p : Fin 4,
      (∀ (side : Fin 2) (k : Fin 4),
        InClass C gTwo (start m) ⟨gTwo,whole side k⟩ ↔ side = 0 ∧ k = p) ∧
      (let s := start m
       let t := portRoom 0 p s
       let w := whole 0 p
       Executes step (prefixWord 0 p) s t ∧
       t.1.2 site (port93 true) = turnJ^[p.val] measuredPort ∧
       (written t).1.2 site site = turnJ^[p.val] measuredWrite ∧
       Executes step sameWord.val.2 t (finish t) ∧ Executes step w s (finish t) ∧
       Seeker.Return.satisfies C hr (finish t) ∧ charge w = keys ∧
       (∀ ε, Seeker.Price086.bill86 ε w = 3*ε) ∧
       ∀ {g : Ctx} (u : Word Fr gTwo g), InClass C gTwo s ⟨g,w.append u⟩ ↔
         (∃ z, Executes step u (finish t) z) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo) := by
  obtain ⟨p,prep⟩ := prepared (start m)
  have L := prep 0
  have read := (selects (side := 0) (p := p) L.2.2.2 p).2 ⟨rfl,rfl⟩
  have pre := prefixRun L.1 read
  have port := carried m 0 p L.2.2.1
  have live := port.2
  have svc := service C hr _ (fun zero => (codes p p).2.2 (live.symm.trans zero))
  have total : Executes step (whole 0 p) (start m) (finish (portRoom 0 p (start m))) :=
    (executes_append step _ _ _ _).2 ⟨_,pre,svc.1⟩
  have cost := wholeKeys (s := start m) p L.2.1
  have adm : InClass C gTwo (start m) ⟨gTwo,whole 0 p⟩ := by
    refine ⟨⟨_,total⟩,?_⟩
    change calibration gTwo (charge (whole 0 p)) ≤ cap C gTwo
    rw [cost]; exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  refine ⟨p,?_,pre,port.1,(writtenHome _).trans port.2,svc.1,total,svc.2,cost,
    Seeker.Service097.priced97 _ cost,?_⟩
  · intro side k
    constructor
    · rintro ⟨⟨y,go⟩,_⟩
      exact (selects (side := side) (p := p) (prep side).2.2.2 k).mp (requiresTest (prep side).1 go)
    · rintro ⟨rfl,rfl⟩; exact adm
  · intro g u
    exact future C total cost u

end Astra.PortDelivery093
