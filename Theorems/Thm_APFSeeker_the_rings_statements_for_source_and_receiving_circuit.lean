/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 152
name: APFSeeker_the_rings_statements_for_source_and_receiving_circuit
title: Rings in the source and receiving circuit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 152, Rings152.lean and its original source and build records.
statement: After one service, matching predictions on both rings reach the actual serial finish; the 160 pairs of primitive post-update readings agree.
-/
import Definitions.Def_APFSeeker_TheRingsForSourceAndReceivingCircuit

set_option autoImplicit false

open LawsOfForm APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open APFMark.Inside (readsCell)

open APFMark.Wired

open APFOccupant.AnyRings APFOccupant.RingWords

open Seeker.Dispatch (Room keys)

open Seeker.Identify150 (Wiring)

open Seeker.Recognition150 (SameWires)

open Seeker.Trial150 (LocalWord Complete home launch)

open Seeker.Prepare150 (atPhase reached)

open Seeker.Domain089 (context89 serveThenSettle89)

namespace Seeker.Rings152

private theorem knockOther (k l : Fin 2) (h : l ≠ k) (n : Nat) (s : Room) :
    context89 (reached k n s).2 l = context89 s.2 l := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change context89 (Knock132.afterMem k _) l = _
    rw [Knock132.contextAction, knockAtCtx, Function.update_of_ne h]
    exact ih

private theorem feedbackOther (k l : Fin 2) (h : l ≠ k) (s : Room) :
    context89 (act (Split150.feedback k) s).2 l = context89 s.2 l := by
  fin_cases k <;> fin_cases l
  · exact False.elim (h rfl)
  · exact congrArg readsCell (the_first_feed_back_runs_the_first_part_and_leaves_the_second s.2).2
  · exact congrArg readsCell (the_second_feed_back_runs_the_second_part_and_leaves_the_first s.2).2
  · exact False.elim (h rfl)

private theorem tickOther (k l : Fin 2) (h : l ≠ k) (s : Room) :
    context89 (act (Split150.tick k) s).2 l = context89 s.2 l := by
  fin_cases k <;> fin_cases l
  · exact False.elim (h rfl)
  · exact congrArg readsCell (a_step_of_the_first_ring_runs_the_first_part_and_leaves_the_second s.2).2
  · exact congrArg readsCell (a_step_of_the_second_ring_runs_the_second_part_and_leaves_the_first s.2).2
  · exact False.elim (h rfl)

private theorem cutOther (k l : Fin 2) (h : l ≠ k) (s : Room) (n : Nat) :
    context89 (Trace150.cut k s n).2 l = context89 s.2 l := by
  induction n with
  | zero => exact feedbackOther k l h s
  | succ n ih => exact (tickOther k l h _).trans ih

theorem other (k l : Fin 2) (h : l ≠ k) (n : Fin 4) (s : Room) :
    context89 (finish k n s).2 l = context89 s.2 l := by
  have stage (q : Room) (r : Nat) : context89 (Series150.stage k q r).2 l = context89 q.2 l := by
    induction r with
    | zero => rfl
    | succ r ih => exact (cutOther k l h _ 5).trans ih
  exact (stage _ 4).trans (knockOther k l h n.val s)

/-- Append the selected prediction experiment to an already completed service.
The final resource account includes the entire old prefix. -/
theorem extend (C : NNReal) (hr : Respects C) (b : Bool) (p : LocalWord) (s : Room)
    (doneP : Complete C hr b p s) (drawn : ∀ i, value (s.2.1 i) = true)
    (w : Wiring) (k : Fin 2) (n : Fin 4) (phase : atPhase k (reached k n.val s) 0)
    (ok : SameWires w) : Complete C hr b (p.append (offer w k n)) (finish k n s) := by
  obtain ⟨old,adm,task,paid,bill,future⟩ := doneP
  have tail := (oneIff w k n s (finish k n s) phase).2 ⟨ok,rfl⟩
  have run := (executes_append step p (offer w k n) _ _).2 ⟨s,old,tail⟩
  have total : charge (p.append (offer w k n)) = keys := by
    rw [charge_append,paid,Finset.union_eq_left.mpr (cost w k n)]
  refine ⟨run,⟨⟨_,run⟩,?_⟩,keepsTask C hr k n s drawn task,total,?_,?_⟩
  · change calibration gTwo (charge _) ≤ cap C gTwo
    rw [total,← paid]
    exact adm.2
  · intro ε
    change ε * calibration gTwo (charge _) = 3 * ε
    rw [total,← paid]
    exact bill ε
  · intro t u
    rw [Close124.fitsAfter C _ run,total]

private theorem sequenceRun {x h : Room} {q : LocalWord} (base : Executes step q x h)
    (a d : Wiring) (k l : Fin 2) (n m : Fin 4)
    (hn : atPhase k (reached k n.val h) 0) (hm : atPhase l (reached l m.val (finish k n h)) 0)
    {t : Room} (go : Executes step ((q.append (offer a k n)).append (offer d l m)) x t) :
    SameWires a ∧ SameWires d := by
  obtain ⟨y,fst,sec⟩ := (executes_append step _ _ _ _).1 go
  obtain ⟨u,oldRun,tail⟩ := (executes_append step _ _ _ _).1 fst
  have hu : u = h := Trial150.sameEnd oldRun base
  rw [hu] at tail
  obtain ⟨ok,hy⟩ := (oneIff a k n h y hn).1 tail
  rw [hy] at sec
  exact ⟨ok,((oneIff d l m _ t hm).1 sec).1⟩

private theorem bothOffer (C : NNReal) (hr : Respects C) (b : Bool)
    (original : Complete C hr b serveThenSettle89 home)
    (k l : Fin 2) (n m : Fin 4)
    (hn : atPhase k (reached k n.val home) 0)
    (hm : atPhase l (reached l m.val (finish k n home)) 0) (a d : Wiring) :
    (InClass C gTwo (launch b) ⟨gTwo,both a d k l n m⟩ ↔ SameWires a ∧ SameWires d) ∧
    (SameWires a → Complete C hr b (first a k n) (finish k n home)) ∧
    ((SameWires a ∧ SameWires d) →
      Complete C hr b (both a d k l n m) (finish l m (finish k n home))) := by
  have firstOK (ok : SameWires a) : Complete C hr b (first a k n) (finish k n home) :=
    extend C hr b serveThenSettle89 home original (Knock132.ownAtSettlement _) a k n hn ok
  have drawn (i : Fin 2) : value ((finish k n home).2.1 i) = true := by
    rw [listed]
    exact Knock132.ownAtSettlement _ _
  have bothOK (ok : SameWires a ∧ SameWires d) :
      Complete C hr b (both a d k l n m) (finish l m (finish k n home)) :=
    extend C hr b (first a k n) (finish k n home) (firstOK ok.1) drawn d l m hm ok.2
  refine ⟨⟨?_,fun ok => (bothOK ok).2.1⟩,firstOK,bothOK⟩
  rintro ⟨⟨t,go⟩,_⟩
  exact sequenceRun original.1 a d k l n m hn hm go

/-- Either ring can go first. Both lengths are fixed before either proposed drawing.
The second check executes from the actual finish of the first on the shared receiver. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (k l : Fin 2) (hne : l ≠ k) :
    HeldGrid138.OriginalRun C hr b k ∧ HeldGrid138.OriginalRun C hr b l ∧
    ∃ n m : Fin 4, let z := finish k n home
      atPhase k (reached k n.val home) 0 ∧ atPhase l (reached l m.val z) 0 ∧
      context89 z.2 l = context89 home.2 l ∧
      ∀ a d : Wiring,
        (InClass C gTwo (launch b) ⟨gTwo,both a d k l n m⟩ ↔ SameWires a ∧ SameWires d) ∧
        (SameWires a → Complete C hr b (first a k n) z) ∧
        ((SameWires a ∧ SameWires d) →
          Complete C hr b (both a d k l n m) (finish l m z)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,run,ad,keysP,price,met,_,held⟩ :=
    Domain089.namedFirst89 C hc hr b
  have original : Complete C hr b serveThenSettle89 home := by
    refine ⟨run,ad,met,keysP,price,?_⟩
    intro t u
    rw [Close124.fitsAfter C _ run,keysP]
  obtain ⟨n,hn⟩ := Prepare150.phaseZero k home (held k)
  let z := finish k n home
  have ov : context89 z.2 l = context89 home.2 l := other k l hne n home
  have still : APFPaper5.K1.SideAndRing.held (context89 z.2 l) := by rw [ov]; exact held l
  obtain ⟨m,hm⟩ := Prepare150.phaseZero l z still
  exact ⟨(HeldGrid138.named C hc hr b k).1,(HeldGrid138.named C hc hr b l).1,
    n,m,hn,hm,ov,bothOffer C hr b original k l n m hn hm⟩

/-- The two rings' off-list primitive gate positions are disjoint. These are
gate locations, not charges in the book. -/
theorem disjointGates : ∀ k l : Fin 2, l ≠ k → ∀ i j : Fin 8, Timed150.j k i ≠ Timed150.j l j := by
  decide +kernel

/-- After one service, matching predictions on both rings reach the actual
serial finish; the 160 pairs of primitive post-update readings agree. -/
theorem matched (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (k l : Fin 2) (hne : l ≠ k) :
    HeldGrid138.OriginalRun C hr b k ∧ HeldGrid138.OriginalRun C hr b l ∧
    ∃ n m : Fin 4, let z := finish k n home
      (∀ (p : Interface149.Phase) (t : Fin 5) (i : Fin 8),
        Active151.original k (reached k n.val home) p t.succ i =
        Active151.original l (reached l m.val z) p t.succ i) ∧
      ∀ a d : Wiring,
        (InClass C gTwo (launch b) ⟨gTwo,both a d k l n m⟩ ↔ SameWires a ∧ SameWires d) ∧
        ((SameWires a ∧ SameWires d) →
          Complete C hr b (first a k n) z ∧ Complete C hr b (both a d k l n m) (finish l m z)) := by
  obtain ⟨left,right,n,m,hn,hm,_,all⟩ := named C hc hr b k l hne
  refine ⟨left,right,n,m,?_,?_⟩
  · intro p t i
    exact (Active151.originalReads _ _ hn p t.succ i).trans
      (Active151.originalReads _ _ hm p t.succ i).symm
  · intro a d
    obtain ⟨iffRun,firstOK,bothOK⟩ := all a d
    exact ⟨iffRun,fun ok => ⟨firstOK ok.1,bothOK ok⟩⟩

end Seeker.Rings152
