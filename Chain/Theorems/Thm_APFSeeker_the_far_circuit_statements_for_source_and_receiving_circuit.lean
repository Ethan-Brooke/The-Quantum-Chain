/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 152
name: APFSeeker_the_far_circuit_statements_for_source_and_receiving_circuit
title: Far circuit in the source and receiving circuit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 152, FarCircuit152.lean and its original source and build records.
statement: The calibrated scratch is fixed by the actually reached keeper, independently of either wiring proposal. On success the same native word carries the original raw source cells into the second circuit and retains both complete task families.
-/
import Definitions.Def_APFSeeker_TheFarCircuitForSourceAndReceivingCircuit

set_option autoImplicit false

open LawsOfForm APFOne APFOne.TurnWriter APFOne.OccupiedFlight

open APFOne.TicksBeforePair (site)

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3

open Seeker.Dispatch (Room keys)

open Seeker.Recognition150 (SameWires)

open Seeker.Identify150 (Wiring)

open Seeker.Trial150 (LocalWord launch home Complete)

open Seeker.TwoHomes145 (remote fly arrived again extra)

open Seeker.RemoteCut152 (remoteEnd)

open Seeker.Rings152 (finish)

open Seeker.RemoteTrial152 (first)

open Seeker.Circuit152 (state load)

open Seeker.Pair083 (named83)

namespace Seeker.FarCircuit152

theorem travels (m : Contact.Memory) (s : Room) (hg : s.1 = (Derivation.flatFinish m).1) :
    Executes step travel s (remoteEnd s) := by
  obtain ⟨here,there⟩ := RemoteCut152.bothBooks m s hg
  have writes : step gTwo gTwo (writer remote) (arrived s) (act (writer remote) (arrived s)) := by
    refine ⟨?_,rfl⟩
    change TwoWaysGrid.gainPair false ((arrived s).1.2 remote remote) ≠ _
    rw [RemoteCut152.sameArrivalGrid hg]
    exact TwoHomes145.guard m
  have service : Executes step (writeServe remote) (arrived s) (remoteEnd s) :=
    ⟨_,writes,(ServingMotion.executes_iff remote _ _).2 ⟨there,rfl⟩⟩
  exact (executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr ⟨_,TwoHomes145.flies _,service⟩,
    (executes_append step _ _ _ _).mpr ⟨_,TwoHomes145.reread remote _ there,TwoHomes145.reread site _ here⟩⟩

theorem travelKeys : keys ∪ charge travel = insert extra keys := by
  have free : charge Load084.sweep84 = ∅ := (Return.pairRun Return.order Trial150.home).2.1
  have h := RemoteCut152.paid
  change keys ∪ charge (travel.append Load084.sweep84) = insert extra keys at h
  simpa only [charge_append,free,Finset.union_empty] using h

/-- The remote word redraws its own listed cells; every off-list raw form, even
on an untested input, reaches the new keeper literally as it was at launch. -/
theorem rawTravel (s : Room) (j : Fin 18) : (remoteEnd s).2.2 j = s.2.2 j := by
  exact APFMark.Inside.a_cell_off_the_list_drawn_is_that_cell APFMark.Inside.twoModulators.dims
    (act (writer remote) (arrived s)).2 j

theorem phaseAtArrival (s : Room) (p : Prepare150.atPhase 0 s 0) :
    Prepare150.atPhase 0 (remoteEnd s) 0 := by
  apply Eq.trans _ p
  apply Prod.ext
  · exact congrArg value (rawTravel s 0)
  · funext i
    exact congrArg value (rawTravel s (Timed150.j 0 i))

/-- Exact raw record of the source gate at the loaded visible destination slot. -/
theorem rawCopy (s : Room) (i : Fin 8) :
    (act load (remoteEnd s)).2.2 (Timed150.j 1 i) = s.2.2 (Timed150.j 0 i) := by
  have index : ∀ i : Fin 8, Circuit152.inlet (Timed150.j 1 i) = Timed150.j 0 i := by decide +kernel
  exact (Circuit152.drawnCell _ _).trans <| (congrArg ((remoteEnd s).2.2) (index i)).trans (rawTravel ..)

theorem firstIff (b : Bool) (u : Wiring) (n : Fin 4)
    (base : Executes step Domain089.serveThenSettle89 (launch b) home)
    (p : Prepare150.atPhase 0 (Prepare150.reached 0 n.val home) 0) (s : Room) :
    Executes step (first u 0 n) (launch b) s ↔ SameWires u ∧ s = finish 0 n home := by
  rw [first,executes_append]
  constructor
  · rintro ⟨t,go,test⟩
    obtain rfl : t = home := Trial150.sameEnd go base
    exact (Rings152.oneIff u 0 n home s p).mp test
  · intro ok
    exact ⟨_,base,(Rings152.oneIff u 0 n home s p).mpr ok⟩

theorem receiverIff (s t : Room) (p : Prepare150.atPhase 0 s 0) (v : Wiring) :
    Executes step (Trial152.receive v ((remoteEnd s).2.1 0)) (remoteEnd s) t ↔
        SameWires v ∧ t = farFinish s := by
  let z := act load (remoteEnd s)
  have h := Monitor152.four v _ z (congrFun (Circuit152.outer _ (remoteEnd s)).2 0)
    (Circuit152.loaded _ (phaseAtArrival s p)) t
  constructor
  · rintro ⟨x,⟨_,eq⟩,rest⟩
    change x = z at eq
    subst x
    exact ((h.mp rest).symm)
  · rintro ⟨good,eq⟩
    exact ⟨z,⟨trivial,rfl⟩,h.mpr ⟨eq,good⟩⟩

theorem fullIff (b : Bool) (u v : Wiring) (n : Fin 4)
    (base : Executes step Domain089.serveThenSettle89 (launch b) home)
    (p : Prepare150.atPhase 0 (Prepare150.reached 0 n.val home) 0) (t : Room) :
    let s := finish 0 n home
    Executes step (full u v n ((remoteEnd s).2.1 0)) (launch b) t ↔
        SameWires u ∧ SameWires v ∧ t = farFinish s := by
  dsimp only
  let s := finish 0 n home
  have carried := travels named83 s (RemoteTrial152.firstGrid ..)
  have exactFirst := firstIff b u n base p
  have next := receiverIff s t (Trial152.sourcePhase n p) v
  rw [full,executes_append]
  constructor
  · rintro ⟨z,before,after⟩
    obtain ⟨h,go,move⟩ := (executes_append step _ _ _ _).mp before
    obtain ⟨accept,rfl⟩ := (exactFirst h).mp go
    obtain rfl : z = remoteEnd s := Trial150.sameEnd move carried
    exact ⟨accept,next.mp after⟩
  · rintro ⟨a,d,e⟩
    exact ⟨_,(executes_append step _ _ _ _).mpr ⟨s,(exactFirst s).mpr ⟨a,rfl⟩,carried⟩,next.mpr ⟨d,e⟩⟩

theorem cost (u v : Wiring) (n : Fin 4) (scratch : Form) (h : charge Domain089.serveThenSettle89 = keys) :
    charge (full u v n scratch) = insert extra keys := by
  have spent : charge (first u 0 n) = keys := by
    rw [first,charge_append,h,Finset.union_eq_left.mpr (Rings152.cost ..)]
  have cheap : charge (Trial152.receive v scratch) ⊆ keys :=
    Finset.union_subset (Circuit152.cheap _) (Monitor152.scheduleCost ..)
  rw [full,charge_append,charge_append,spent,travelKeys]
  exact Finset.union_eq_left.mpr (cheap.trans (Finset.subset_insert _ _))

theorem retained (C : NNReal) (hr : Respects C) (n : Fin 4) (p : V3) (hp : p = site ∨ p = remote) :
    let s := finish 0 n home
    ∀ d ∈ (alignTwo C hr p).carried, d.val (Return.cls C (farFinish s)) = true := by
  dsimp only
  let s := finish 0 n home
  have outer := Monitor152.endFields (act load (remoteEnd s)) 4
  have before := Circuit152.outer (fun x => Circuit152.cell (Circuit152.inlet x)) (remoteEnd s)
  have preserved : (farFinish s).1 = (RemoteCut152.stable s).1 :=
    (outer.1.trans before.1).trans (Return.pairRun Return.order _).2.2.1.symm
  apply RemoteCut152.bothTasks C hr named83 s (farFinish s) (RemoteTrial152.firstGrid ..) preserved _ p hp
  intro i
  rw [show (farFinish s).2.1 = (remoteEnd s).2.1 from outer.2.trans before.2]
  exact RemoteCut152.drawn s i

private theorem accounting (C : NNReal) (w : LocalWord) (x z : Room) (a d : Prop)
    (go : ∀ t, Executes step w x t ↔ a ∧ d ∧ t = z) (pay : charge w = insert extra keys) :
    (InClass C gTwo x ⟨gTwo,w⟩ ↔ a ∧ d ∧ 4 ≤ cap C gTwo) ∧
    (∀ ε, Price086.bill86 ε w = 4 * ε) ∧
    (a → d → ∀ {g : Ctx} (tail : Word Fr gTwo g), InClass C gTwo x ⟨g,w.append tail⟩ ↔
      (∃ t, Executes step tail z t) ∧ calibration gTwo (insert extra keys ∪ charge tail) ≤ cap C gTwo) := by
  have amount : calibration gTwo (charge w) = 4 := by rw [pay,TwoHomes145.size]
  refine ⟨?_,?_,?_⟩
  · change ((∃ t, Executes step w x t) ∧ calibration gTwo (charge w) ≤ _) ↔ _
    rw [amount]
    constructor
    · rintro ⟨⟨t,r⟩,budget⟩
      obtain ⟨h,j,_⟩ := (go t).mp r
      exact ⟨h,j,budget⟩
    · rintro ⟨h,j,budget⟩
      exact ⟨⟨z,(go z).mpr ⟨h,j,rfl⟩⟩,budget⟩
  · intro ε
    change ε * calibration gTwo (charge w) = _
    rw [amount,mul_comm]
  · intro h j g tail
    simpa only [pay] using Close124.fitsAfter C w ((go z).mpr ⟨h,j,rfl⟩) tail

/-- The calibrated scratch is fixed by the actually reached keeper, independently
of either wiring proposal. On success the same native word carries the original
raw source cells into the second circuit and retains both complete task families. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    (⟨gTwo,alignTwo C hr remote⟩ ∈ actualJointTwo C hr remote) ∧
    (∃ pr : Pr gTwo, pr.val = ⟨gTwo,writeServe remote⟩ ∧
      pr ∈ Retarget.joints C hr gTwo (alignTwo C hr remote).carried) ∧
    ∃ n : Fin 4, let s := finish 0 n home
      let scratch := (remoteEnd s).2.1 0
      state (act load (remoteEnd s)) = Hidden151.held 0 ∧
      (∀ i, (act load (remoteEnd s)).2.2 (Timed150.j 1 i) = s.2.2 (Timed150.j 0 i)) ∧
      ∀ u v : Wiring, let w := full u v n scratch
        (SameWires u → Complete C hr b (first u 0 n) s) ∧
        (∀ t, Executes step w (launch b) t ↔ SameWires u ∧ SameWires v ∧ t = farFinish s) ∧
        (InClass C gTwo (launch b) ⟨gTwo,w⟩ ↔ SameWires u ∧ SameWires v ∧ 4 ≤ cap C gTwo) ∧
        charge w = insert extra keys ∧ (∀ ε, Price086.bill86 ε w = 4 * ε) ∧
        (SameWires u → SameWires v →
          (∀ p, p = site ∨ p = remote → ∀ d ∈ (alignTwo C hr p).carried, d.val (Return.cls C (farFinish s)) = true) ∧
          ∀ {g : Ctx} (tail : Word Fr gTwo g), InClass C gTwo (launch b) ⟨g,w.append tail⟩ ↔
            (∃ t, Executes step tail (farFinish s) t) ∧ calibration gTwo (insert extra keys ∪ charge tail) ≤ cap C gTwo) := by
  obtain ⟨orig,n,phase,init⟩ := Recognition150.named C hc hr b 0
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,base,_,old,_,_,_,_⟩ := Domain089.namedFirst89 C hc hr b
  let s := finish 0 n home
  refine ⟨orig,Set.mem_singleton _,Anchored130.writerProtocol C hr remote,n,
      Circuit152.loaded _ (phaseAtArrival s (Trial152.sourcePhase n phase)),rawCopy s,?_⟩
  intro u v
  dsimp only
  have actual := fullIff b u v n base phase
  have paid := cost u v n ((remoteEnd s).2.1 0) old
  obtain ⟨ad,bill,later⟩ := accounting C (full u v n ((remoteEnd s).2.1 0)) (launch b)
    (farFinish s) (SameWires u) (SameWires v) actual paid
  refine ⟨?_,actual,ad,paid,bill,?_⟩
  · intro a
    simpa only [first,Rings152.offer,Rings152.finish,Recognition150.test,Word.append_assoc] using ((init u).2 a).1
  · intro a d
    exact ⟨retained C hr n,fun tail => later a d tail⟩

end Seeker.FarCircuit152
