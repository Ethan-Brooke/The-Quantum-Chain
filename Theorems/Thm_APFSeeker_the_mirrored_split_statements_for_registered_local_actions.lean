/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_the_mirrored_split_statements_for_registered_local_actions
title: Mirrored split in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, MirroredSplit146.lean and its original source and build records.
statement: Establishes mirrored split results for registered local actions, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheMirroredSplitForRegisteredLocalActions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.TwoHomes145 (remote extra closed checked)

open Seeker.Return (cls)

namespace Seeker.Exchange146

theorem splitRun (m : Seeker.Contact.Memory) (first : Bool) :
    Executes step (split first) (closed m) (Split146.endpoint m) := by
  have moved : Executes step Split146.flight (closed m) (Split146.pre m) :=
    (executes_append step _ _ _ _).2 ⟨_,FieldLap130.run true _,FieldLap130.run true _⟩
  exact (executes_append step _ _ _ _).2 ⟨_,moved,Split146.runPair m first⟩

theorem mirrorRun (m : Seeker.Contact.Memory) (first : Bool) :
    Executes step (word (split first)) (closed m) (mirrorEnd m) := by
  have exchanged := (exactWord _ _ _).2 (splitRun m first)
  have r := negRun _ _ _ exchanged
  change Executes step (word (split first)) (@neg gTwo (room (closed m))) (mirrorEnd m) at r
  have start : @neg gTwo (room (closed m)) = closed m :=
    (congrArg (@neg gTwo) (closedSwap m)).trans (negTwice _)
  rwa [start] at r

theorem mirrorEntry (m : Seeker.Contact.Memory) (axis turn : Bool) (p : V3) :
    (mirrorEnd m).1.1 (TiedGrid.wayRec axis (0,0) p turn) = true ↔
      p = Split146.whereAt (!axis) ∧ turn = true := by
  cases axis
  · exact Split146.wayEntry m true turn p
  · exact Split146.wayEntry m false turn p

theorem differentBooks (m : Seeker.Contact.Memory) :
    (mirrorEnd m).1.1 ≠ (Split146.endpoint m).1.1 := by
  intro e
  have old := (Split146.wayEntry m true true site).2 ⟨rfl,rfl⟩
  have k : (mirrorEnd m).1.1 (TiedGrid.wayRec true (0,0) site true) = true := e.symm ▸ old
  exact (by decide : site ≠ remote) ((mirrorEntry m true true site).1 k).1

theorem mirrorTasks (C : NNReal) (hr : Respects C) (m : Seeker.Contact.Memory)
    (p : V3) (hp : p = site ∨ p = remote) :
    ∀ t ∈ (alignTwo C hr p).carried, t.val (cls C (mirrorEnd m)) = true := by
  intro t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val (mirrorEnd m) = true
  rcases Finset.mem_insert.mp hd with h | h
  · subst d
    rcases hp with rfl | rfl
    · exact (Split146.homeBits m).1
    · exact (Split146.homeBits m).2
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ServingMotion.finish_side _ i

private theorem splitSpent (first : Bool) : insert extra keys ∪ charge (split first) = Split146.spent := by
  have h := Split146.chargeHistory first
  simpa only [Split146.history,split,charge_append,TwoHomes145.rereadKeys,Finset.union_assoc] using h

theorem mirrorCharge (first : Bool) : charge (mirrorHistory first) = mirrorSpent := by
  calc
    _ = charge checked ∪ charge (word (split first)) :=
      @charge_append gTwo gTwo gTwo checked (word (split first))
    _ = mirrorSpent := by
      rw [TwoHomes145.rereadKeys,whole,mirrorSpent,← splitSpent first,Finset.map_union,oldFixed]

theorem mirrorSize : calibration gTwo mirrorSpent = 6 := by
  change (((Split146.spent.map embed).card : Nat) : NNReal) = 6
  rw [Finset.card_map]
  exact Split146.size

theorem namedMirror (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (b : Bool) (m : Seeker.Contact.Memory) (first : Bool) :
    let x := FirstPairRecord.start site b m
    let z := mirrorEnd m
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    (⟨gTwo,alignTwo C hr remote⟩ ∈ actualJointTwo C hr remote) ∧
    Derivation.sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step Derivation.sameWord.val.2 x (Derivation.flatFinish m) ∧
    InClass C gTwo x Derivation.sameWord.val ∧
    Executes step (mirrorHistory first) x z ∧
    (∀ p, p = site ∨ p = remote → ∀ t ∈ (alignTwo C hr p).carried, t.val (cls C z) = true) ∧
    charge (mirrorHistory first) = mirrorSpent ∧
    (∀ ε, Price086.bill86 ε (mirrorHistory first) = 6*ε) ∧
    (InClass C gTwo x ⟨gTwo,mirrorHistory first⟩ ↔ 6 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,(mirrorHistory first).append u⟩ ↔
      (∃ t, Executes step u z t) ∧ calibration gTwo (mirrorSpent ∪ charge u) ≤ cap C gTwo) := by
  intro x z
  obtain ⟨old,new,member,serves,ad,_,_,_,_,_,_,_,_,_⟩ := TwoHomes145.twoHomes C hc hr b m
  have total : Executes step (mirrorHistory first) x z :=
    (executes_append step _ _ _ _).2 ⟨_,(TwoHomes145.observed C hc hr b m).1,mirrorRun m first⟩
  refine ⟨old,new,member,serves,ad,total,mirrorTasks C hr m,mirrorCharge first,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge (mirrorHistory first)) = _
    rw [mirrorCharge,mirrorSize,mul_comm]
  · change ((∃ t, Executes step (mirrorHistory first) x t) ∧ calibration gTwo (charge (mirrorHistory first)) ≤ _) ↔ _
    rw [mirrorCharge,mirrorSize,and_iff_right ⟨_,total⟩]
  · intro j u
    simpa only [mirrorCharge] using Close124.fitsAfter C (mirrorHistory first) total u

end Seeker.Exchange146
