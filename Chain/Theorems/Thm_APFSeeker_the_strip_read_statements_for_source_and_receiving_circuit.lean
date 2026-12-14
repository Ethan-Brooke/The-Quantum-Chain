/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 152
name: APFSeeker_the_strip_read_statements_for_source_and_receiving_circuit
title: Strip read in the source and receiving circuit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 152, StripRead152.lean and its original source and build records.
statement: Any chosen round/back word per cut and any eight fixed questions about its end pair still fail to implement all the native B06 admission answers.
-/
import Definitions.Def_APFSeeker_TheStripReadForSourceAndReceivingCircuit

set_option autoImplicit false

open LawsOfForm APFOne APFOne.OccupiedFlight APFPaper1.Continuation

open APFPaper5.K1.SideAndRing (held)

open Seeker.Domain089 (serveThenSettle89 context89)

open Seeker.Interface149 (Phase)

open Seeker.Identify150 (switched)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord launch home Complete)

open Seeker.StripTable152 (Cut Gates observed ports)

namespace Seeker.StripRead152

theorem current (k : Fin 2) (s : Room) (hp : Prepare150.atPhase k s 0) (q : Cut) :
    context89 (rawAt k s q).2 k = (switched q.1,observed q) := by
  have order : ∀ p : Phase, Prepare150.nextPhase 0 p.val = p := by decide +kernel
  have atp := Series150.phase k s 0 hp q.1.val
  rw [order] at atp
  exact Trace150.cutReading k _ q.1 atp _

/-- Each prefix of the twenty-update serial experiment has its own complete
original-family execution and exact spent-key guard at the indicated cut. -/
theorem prefixComplete (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (k : Fin 2) (n : Fin 4) (hp : Prepare150.atPhase k (prepared k n) 0) (q : Cut) :
    Complete C hr b (toCut k n q) (rawAt k (prepared k n) q) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,served,allowed,spent,_,taskS,_,_⟩ :=
    Domain089.namedFirst89 C hc hr b
  let s := prepared k n
  let u := Series150.stage k s q.1.val
  have order : ∀ p : Phase, Prepare150.nextPhase 0 p.val = p := by decide +kernel
  have atp := Series150.phase k s 0 hp q.1.val
  rw [order] at atp
  have run : Executes step (toCut k n q) (launch b) (rawAt k s q) :=
    (executes_append step _ _ _ _).2 ⟨u,(executes_append step _ _ _ _).2
      ⟨s,(executes_append step _ _ _ _).2 ⟨_,served,Prepare150.runs k _ _⟩,
        Series150.runs k s 0 hp _⟩, FusedTrace150.traceRuns k u _ atp _⟩
  have total : charge (toCut k n q) = keys := by
    simp only [toCut,charge_append,spent,Finset.union_eq_left.mpr (Prepare150.cost k n.val),
      Finset.union_eq_left.mpr (Series150.cost k 0 _),Finset.union_eq_left.mpr (FusedTrace150.traceCost k _ _)]
  have ck := allowed.2
  change calibration gTwo (charge serveThenSettle89) ≤ cap C gTwo at ck
  rw [spent] at ck
  have own : ∀ i, value (u.2.1 i) = true := by
    intro i
    dsimp only [u,s,prepared]
    rw [Series150.listed,Prepare150.own]
    exact Knock132.ownAtSettlement _ _
  have ts : Return.satisfies C hr s :=
    Prepare150.task C hr k _ home (Knock132.ownAtSettlement _) taskS
  refine ⟨run,⟨⟨_,run⟩,?_⟩,Trace150.cutTask C hr k u _ own
    (Series150.keepsTask C hr s u (Series150.grid k s _) own ts),total,?_,?_⟩
  · change calibration gTwo (charge _) ≤ cap C gTwo
    rwa [total]
  · intro ε
    change ε * calibration gTwo (charge _) = 3 * ε
    rw [total,ServingMotion.exact_bill APFOne.TicksBeforePair.site,mul_comm]
  · intro t v
    rw [Close124.fitsAfter C _ run,total]

/-- A particular old-key interior word, offered at a chosen cut of the original
trial. An accepted probe restores the entire room and has the complete prefix bill. -/
theorem checkGate (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (k : Fin 2) (n : Fin 4) (hp : Prepare150.atPhase k (prepared k n) 0)
    (q : Cut) (i : Fin 8) :
    let w := (toCut k n q).append (Tap150.test (Timed150.j k i))
    (InClass C gTwo (launch b) ⟨gTwo,w⟩ ↔ observed q i = true) ∧
    (observed q i = true → Complete C hr b w (rawAt k (prepared k n) q)) ∧ charge w = keys := by
  have h := Cells151.completeRead C hr b _ _ (prefixComplete C hc hr b k n hp q)
    (.inr (Timed150.j k i))
  have bit : Cells151.bit (rawAt k (prepared k n) q) (.inr (Timed150.j k i)) = observed q i := by
    change value ((rawAt k (prepared k n) q).2.2 (Timed150.j k i)) = _
    rw [Timed150.rawGate, current k _ hp q]
  simpa only [bit,Cells151.readCell] using h

/-- The lower bound only asks the proposed interface to preserve the admission
answers of the eight fixed physical words. It need not provide a raw-state map. -/
theorem admissionLowerBound (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (k : Fin 2) (n : Fin 4) (hp : Prepare150.atPhase k (prepared k n) 0)
    {α : Type*} [Fintype α] (encode : Cut → α) (ask : α → Fin 8 → Prop)
    (reflects : ∀ q i, ask (encode q) i ↔ InClass C gTwo (launch b)
      ⟨gTwo,(toCut k n q).append (Tap150.test (Timed150.j k i))⟩) : 16 ≤ Fintype.card α := by
  classical
  apply StripTable152.stateLowerBound encode (fun x i => decide (ask x i))
  intro q
  funext i
  exact Bool.eq_iff_iff.mpr ((decide_eq_true_iff).trans
    ((reflects q i).trans (checkGate C hc hr b k n hp q i).1))

/-- Keeping the two prescribed output signs, any additional interrogation
state must still accept at least five distinct values on this finite sector. -/
theorem extraAdmissionBound (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (k : Fin 2) (n : Fin 4) (hp : Prepare150.atPhase k (prepared k n) 0)
    {α : Type*} [Fintype α] (extra : Cut → α) (ask : (ℤ × ℤ) → α → Fin 8 → Prop)
    (reflects : ∀ q i, ask (ports (observed q)) (extra q) i ↔ InClass C gTwo (launch b)
      ⟨gTwo,(toCut k n q).append (Tap150.test (Timed150.j k i))⟩) : 5 ≤ Fintype.card α := by
  classical
  apply StripTable152.extraLowerBound extra (fun x a i => decide (ask x a i))
  intro q
  funext i
  exact Bool.eq_iff_iff.mpr ((decide_eq_true_iff).trans
    ((reflects q i).trans (checkGate C hc hr b k n hp q i).1))

/-- Any chosen round/back word per cut and any eight fixed questions about its
end pair still fail to implement all the native B06 admission answers. -/
theorem noSettleAdmission (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (k : Fin 2) (n : Fin 4) (hp : Prepare150.atPhase k (prepared k n) 0) (seed : ℤ × ℤ) :
    ¬ ∃ (send : Cut → List Bool) (ask : (ℤ × ℤ) → Fin 8 → Prop), ∀ q i,
      ask (StripTable152.walk (send q) seed) i ↔ InClass C gTwo (launch b)
        ⟨gTwo,(toCut k n q).append (Tap150.test (Timed150.j k i))⟩ := by
  classical
  rintro ⟨send,ask,h⟩
  apply StripTable152.noSettleWords seed
  refine ⟨send,(fun x i => decide (ask x i)),fun q => funext fun i => ?_⟩
  exact Bool.eq_iff_iff.mpr ((decide_eq_true_iff).trans
    ((h q i).trans (checkGate C hc hr b k n hp q i).1))

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) :
    HeldGrid138.OriginalRun C hr b k ∧ ∃ n : Fin 4, let s := prepared k n
      Complete C hr b (Series150.serial k n) (Series150.stage k s 4) ∧
      (∀ q : Cut, context89 (rawAt k s q).2 k = (switched q.1, observed q)) ∧
      (¬ InClass C gTwo (launch b) ⟨gTwo,(toCut k n (0,0)).append (Tap150.test (Timed150.j k 1))⟩) ∧
      Complete C hr b ((toCut k n (0,1)).append (Tap150.test (Timed150.j k 1))) (rawAt k s (0,1)) ∧
      (¬ ∃ ask : Bool → (ℤ × ℤ) → Prop, ∀ q : Cut, let x := context89 (rawAt k s q).2 k
          ask x.1 (ports x.2) ↔ held x) := by
  obtain ⟨orig,n,hp,done,_⟩ := Series150.named C hc hr b k
  have h0 := checkGate C hc hr b k n hp (0,0) 1
  have h1 := checkGate C hc hr b k n hp (0,1) 1
  refine ⟨orig,n,done,current k _ hp,?_,h1.2.1 StripTable152.gateCollision.2.2,?_⟩
  · intro yes
    exact Bool.false_ne_true (StripTable152.gateCollision.2.1.symm.trans (h0.1.mp yes))
  · rintro ⟨ask,h⟩
    apply StripTable152.noHeldDecoder
    refine ⟨ask,fun q => ?_⟩
    have actual := h q
    dsimp only at actual
    rw [current k (prepared k n) hp q] at actual
    exact actual

end Seeker.StripRead152
