/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 152
name: APFSeeker_the_remote_cut_statements_for_source_and_receiving_circuit
title: Remote cut in the source and receiving circuit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 152, RemoteCut152.lean and its original source and build records.
statement: Establishes remote cut results for source and receiving circuit, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheRemoteCutForSourceAndReceivingCircuit

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3

open APFOne APFOne.OccupiedFlight APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFMark.Inside (twoModulators sideAt drawCell marksAt)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Derivation (flatFinish)

open Seeker.TwoHomes145 (remote fly arrived extra readHome again)

open LawsOfForm

namespace Seeker.RemoteCut152

private theorem lapCong (arm : Bool) {s t : Room} (h : s.1 = t.1) :
    (FieldLap130.afterLap arm s).1 = (FieldLap130.afterLap arm t).1 := by
  rcases s with ⟨g,m⟩
  rcases t with ⟨h',n⟩
  change g = h' at h
  subst h'
  cases arm <;> rfl

theorem sameArrivalGrid {s t : Room} (h : s.1 = t.1) : (arrived s).1 = (arrived t).1 := by
  exact lapCong false (lapCong false (lapCong true (lapCong true h)))

private theorem writeCong {s t : Room} (h : s.1 = t.1) :
    (act (writer remote) s).1 = (act (writer remote) t).1 := by
  rcases s with ⟨g,m⟩
  rcases t with ⟨h',n⟩
  change g = h' at h
  subst h'
  rfl

theorem sameRemoteGrid {s t : Room} (h : s.1 = t.1) :
    (remoteEnd s).1 = (remoteEnd t).1 := writeCong (sameArrivalGrid h)

theorem bothBooks (m : Memory) (s : Room) (hg : s.1 = (flatFinish m).1) :
    (remoteEnd s).1.1 (pairKey site) = true ∧ (remoteEnd s).1.1 (pairKey remote) = true := by
  rw [sameRemoteGrid hg]
  exact (TwoHomes145.keptAtBoth m).2

theorem drawn (s : Room) (i : Fin 2) : value ((remoteEnd s).2.1 i) = true := by
  change value (drawCell twoModulators.dims (act (writer remote) (arrived s)).2
    (.beside (embed (marksAt twoModulators Finset.univ i)) (.var i.val))) = true
  rw [show marksAt twoModulators Finset.univ i = marked by
    unfold marksAt APFMark.Listed.marksAt
    exact if_pos (Finset.mem_univ _)]
  rfl

theorem sweepOwn (l : List (Fin 8)) (s : Room) (i : Fin 2) :
    value ((Return.settle l s).2.1 i) = value (s.2.1 i) := by
  induction l generalizing s with
  | nil => rfl
  | cons k l ih =>
    change value ((Return.settle l (Return.update k s)).2.1 i) = _
    rw [ih]
    fin_cases i <;> rfl

theorem atStable (s : Room) :
    (∀ i : Fin 2, value ((stable s).2.1 i) = true) ∧
    ∀ k : Fin 2, APFPaper5.K1.SideAndRing.held (Domain089.context89 (stable s).2 k) := by
  refine ⟨fun i => (sweepOwn Return.order _ i).trans (drawn _ i),?_⟩
  intro k
  have h := Return.bothSettled (remoteEnd s)
  fin_cases k
  · exact h.1
  · exact h.2.1

theorem runs (m : Memory) (s : Room) (hg : s.1 = (flatFinish m).1) :
    Executes step remoteWord s (stable s) := by
  obtain ⟨homeKey,farKey⟩ := bothBooks m s hg
  have writes : step gTwo gTwo (writer remote) (arrived s) (act (writer remote) (arrived s)) := by
    refine ⟨?_,rfl⟩
    change TwoWaysGrid.gainPair false ((arrived s).1.2 remote remote) ≠ _
    rw [sameArrivalGrid hg]
    exact TwoHomes145.guard m
  have keep : Executes step (writeServe remote) (arrived s) (remoteEnd s) := by
    exact ⟨_, writes, (ServingMotion.executes_iff remote _ _).2 ⟨farKey,rfl⟩⟩
  have reread : Executes step again (remoteEnd s) (remoteEnd s) :=
    (executes_append step _ _ _ _).2 ⟨_,TwoHomes145.reread remote _ farKey,TwoHomes145.reread site _ homeKey⟩
  have swept := (Return.pairRun Return.order (remoteEnd s)).1
  apply (executes_append step _ _ _ _).2
  refine ⟨_,(executes_append step _ _ _ _).2 ⟨_,?_,reread⟩,swept⟩
  exact (executes_append step _ _ _ _).2 ⟨_,TwoHomes145.flies s,keep⟩

theorem paid : keys ∪ charge remoteWord = insert extra keys := by
  have h := TwoHomes145.rereadKeys
  have sweep : charge Load084.sweep84 = ∅ := (Return.pairRun Return.order (TwoHomes145.closed Pair083.named83)).2.1
  simpa only [TwoHomes145.checked,TwoHomes145.history,remoteWord,charge_append,Coupling.cost.2.1,sweep,
    Finset.union_empty,Finset.union_assoc] using h

theorem bothTasks (C : NNReal) (hr : Respects C) (m : Memory) (s t : Room)
    (hg : s.1 = (flatFinish m).1) (eq : t.1 = (stable s).1)
    (own : ∀ i : Fin 2, value (t.2.1 i) = true) (p : V3) (whereAt : p = site ∨ p = remote) :
    ∀ d ∈ (alignTwo C hr p).carried, d.val (Return.cls C t) = true := by
  intro d hd
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hd
  change a.val t = true
  rcases Finset.mem_insert.mp ha with e | member
  · subst a
    change t.1.1 (pairKey p) = true
    rw [eq,show (stable s).1 = (remoteEnd s).1 from (Return.pairRun Return.order _).2.2.1]
    rcases whereAt with rfl | rfl
    · exact (bothBooks m s hg).1
    · exact (bothBooks m s hg).2
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp member
    change sideAt twoModulators.dims twoModulators.content i t.2 = true
    unfold sideAt
    rw [show value (t.2.1 i) = true from own i, Bool.true_or]

end Seeker.RemoteCut152
