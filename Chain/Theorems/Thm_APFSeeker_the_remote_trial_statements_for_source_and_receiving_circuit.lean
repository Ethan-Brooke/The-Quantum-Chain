/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 152
name: APFSeeker_the_remote_trial_statements_for_source_and_receiving_circuit
title: Remote trial in the source and receiving circuit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 152, RemoteTrial152.lean and its original source and build records.
statement: Two physical monitor offers separated by actual transport, remote service, two address reads and settling. One pair of preparation lengths serves every pair of candidate wirings. The marks belong to the common receiver.
-/
import Definitions.Def_APFSeeker_TheRemoteTrialForSourceAndReceivingCircuit

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.OccupiedFlight

open APFOne.TicksBeforePair (site)

open APFOne.TurnWriter (writeServe)

open Seeker.Dispatch (Room keys)

open Seeker.Identify150 (Wiring)

open Seeker.Recognition150 (SameWires)

open Seeker.Domain089 (serveThenSettle89)

open Seeker.Trial150 (LocalWord home launch Complete)

open Seeker.TwoHomes145 (remote extra)

open Seeker.Pair083 (named83)

open Seeker.Rings152 (offer finish)

open Seeker.RemoteCut152 (remoteWord stable)

namespace Seeker.RemoteTrial152

theorem firstGrid (i : Fin 2) (n : Fin 4) :
    (finish i n home).1 = (Derivation.flatFinish named83).1 :=
  (Rings152.grid ..).trans (Return.pairRun Return.order _).2.2.1

private theorem exactRun (b : Bool) (u v : Wiring) (i j : Fin 2) (n q : Fin 4)
    (base : Executes step serveThenSettle89 (launch b) home)
    (p : Prepare150.atPhase i (Prepare150.reached i n.val home) 0)
    (r : Prepare150.atPhase j (Prepare150.reached j q.val (stable (finish i n home))) 0)
    (t : Room) :
    Executes step (word u v i j n q) (launch b) t ↔
    SameWires u ∧ SameWires v ∧ t = finish j q (stable (finish i n home)) := by
  have crossing := RemoteCut152.runs named83 _ (firstGrid i n)
  constructor
  · rintro go
    obtain ⟨z,part,tail⟩ := (executes_append step _ _ _ _).mp go
    obtain ⟨s,head,middle⟩ := (executes_append step _ _ _ _).mp part
    obtain ⟨h,served,check⟩ := (executes_append step _ _ _ _).mp head
    obtain rfl : h = home := Trial150.sameEnd served base
    obtain ⟨yes,rfl⟩ := (Rings152.oneIff _ _ _ _ _ p).mp check
    obtain rfl : z = stable (finish i n home) := Trial150.sameEnd middle crossing
    exact ⟨yes,(Rings152.oneIff _ _ _ _ _ r).mp tail⟩
  · rintro ⟨ok1,ok2,rfl⟩
    have beginRun := (executes_append step _ _ _ _).mpr ⟨_,base,
      (Rings152.oneIff u i n _ _ p).mpr ⟨ok1,rfl⟩⟩
    exact (executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr
      ⟨_,beginRun,crossing⟩,(Rings152.oneIff v j q _ _ r).mpr ⟨ok2,rfl⟩⟩

private theorem keysFirst (u : Wiring) (i : Fin 2) (n : Fin 4)
    (h : charge serveThenSettle89 = keys) : charge (first u i n) = keys := by
  rw [first,charge_append,h,Finset.union_eq_left.mpr (Rings152.cost ..)]

theorem chargeWord (u v : Wiring) (i j : Fin 2) (n q : Fin 4)
    (h : charge serveThenSettle89 = keys) : charge (word u v i j n q) = insert extra keys := by
  rw [word,charge_append,charge_append,keysFirst _ _ _ h,RemoteCut152.paid]
  exact Finset.union_eq_left.mpr ((Rings152.cost ..).trans (Finset.subset_insert _ _))

/-- Two physical monitor offers separated by actual transport, remote service,
two address reads and settling. One pair of preparation lengths serves every pair
of candidate wirings. The marks belong to the common receiver. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (i j : Fin 2) :
    HeldGrid138.OriginalRun C hr b i ∧
    (⟨gTwo,alignTwo C hr remote⟩ ∈ actualJointTwo C hr remote) ∧
    (∃ pr : Pr gTwo, pr.val = ⟨gTwo,writeServe remote⟩ ∧
      pr ∈ Retarget.joints C hr gTwo (alignTwo C hr remote).carried) ∧
    ∃ n q : Fin 4, let s := finish i n home
      let z := finish j q (stable s)
      ∀ u v : Wiring, let w := word u v i j n q
        (InClass C gTwo (launch b) ⟨gTwo,first u i n⟩ ↔ SameWires u) ∧
        (SameWires u → Complete C hr b (first u i n) s) ∧
        (∀ t, Executes step w (launch b) t ↔ SameWires u ∧ SameWires v ∧ t = z) ∧
        (InClass C gTwo (launch b) ⟨gTwo,w⟩ ↔ SameWires u ∧ SameWires v ∧ 4 ≤ cap C gTwo) ∧
        charge w = insert extra keys ∧ (∀ ε, Price086.bill86 ε w = 4 * ε) ∧
        (SameWires u → SameWires v →
          (∀ p, p = site ∨ p = remote → ∀ d ∈ (alignTwo C hr p).carried, d.val (Return.cls C z) = true) ∧
          ∀ {g : Ctx} (suffix : Word Fr gTwo g), InClass C gTwo (launch b) ⟨g,w.append suffix⟩ ↔
            (∃ t, Executes step suffix z t) ∧ calibration gTwo (insert extra keys ∪ charge suffix) ≤ cap C gTwo) := by
  obtain ⟨orig,n,hp,initial⟩ := Recognition150.named C hc hr b i
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,base,_,old,_,_,_,_⟩ := Domain089.namedFirst89 C hc hr b
  let s := finish i n home
  obtain ⟨q,hring⟩ := Prepare150.phaseZero j (stable s) ((RemoteCut152.atStable s).2 j)
  refine ⟨orig,Set.mem_singleton _,Anchored130.writerProtocol C hr remote,n,q,?_⟩
  dsimp only
  intro u v
  let z := finish j q (stable s)
  have actual := exactRun b u v i j n q base hp hring
  have price := chargeWord u v i j n q old
  have amount : calibration gTwo (charge (word u v i j n q)) = 4 := by rw [price,TwoHomes145.size]
  refine ⟨?_,?_,actual,?_,price,?_,?_⟩
  · simpa only [Recognition150.test,first,offer,Word.append_assoc] using (initial u).1
  · intro good
    have h := ((initial u).2 good).1
    simpa only [Recognition150.test,first,offer,Rings152.finish,Word.append_assoc] using h
  · change ((∃ t, Executes step _ (launch b) t) ∧ calibration gTwo (charge _) ≤ _) ↔ _
    rw [amount]
    constructor
    · rintro ⟨⟨t,x⟩,budget⟩
      obtain ⟨a,d,_⟩ := (actual t).mp x
      exact ⟨a,d,budget⟩
    · rintro ⟨a,d,budget⟩
      exact ⟨⟨z,(actual z).mpr ⟨a,d,rfl⟩⟩,budget⟩
  · intro ε
    change ε * calibration gTwo (charge (word u v i j n q)) = _
    rw [amount,mul_comm]
  · intro a d
    refine ⟨?_,?_⟩
    · apply RemoteCut152.bothTasks C hr named83 s z (firstGrid i n) (Rings152.grid ..)
      intro k
      rw [Rings152.listed]
      exact (RemoteCut152.atStable s).1 k
    · intro g suffix
      simpa only [price] using Close124.fitsAfter C _ ((actual z).mpr ⟨a,d,rfl⟩) suffix

end Seeker.RemoteTrial152
