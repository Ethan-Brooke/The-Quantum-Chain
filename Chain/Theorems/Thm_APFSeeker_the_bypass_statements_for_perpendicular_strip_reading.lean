/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 148
name: APFSeeker_the_bypass_statements_for_perpendicular_strip_reading
title: Bypass in the perpendicular strip reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 148, Bypass148.lean and its original source and build records.
statement: From the same actually reached cut one can simply finish the clock. The complete B06 task is still served, the detector remains blank, and the pickup is retained.
-/
import Definitions.Def_APFSeeker_TheBypassForPerpendicularStripReading

set_option autoImplicit false

namespace Seeker.Bypass148

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Trial142 (context tick reached served)

open TrialField140 (liftRoom)

open Receiver148 (pick pickupKey detectorKey pickupAddr toCut cut)

theorem alignRun (s : StQ (context 13)) : Executes stepQO align s (advance s) :=
  ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem alignCost : charge align = ∅ := by
  simp [align,Word.single,tick,charge,keptByFragments,keptFrag,TiedGrid.kf]

/-- Both final ticks preserve the complete book and mark memory of the actual pickup history. -/
theorem kept (s : StQ gTwo) :
    (advance (cut s)).1.1.1 = Function.update s.1.1.1 pickupKey true ∧
    (advance (cut s)).2 = s.2 := by
  have ticks (u : StQ (context 13)) :
      (advance u).1.1.1 = u.1.1.1 ∧ (advance u).2 = u.2 := ⟨rfl,rfl⟩
  obtain ⟨sameBook,sameMarks⟩ := ticks (cut s)
  obtain ⟨book,marks⟩ := Receiver148.atCut s
  exact ⟨sameBook.trans book,sameMarks.trans marks⟩

theorem retainedTask (C : NNReal) (hr : Respects C) (s : StQ gTwo)
    (before : Return.satisfies C hr (s.1.1,s.2)) :
    Return.satisfies C hr ((advance (cut s)).1.1,(advance (cut s)).2) := by
  intro t ht
  have ok := before t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val (s.1.1,s.2) = true at ok
  change d.val _ = true
  rcases Finset.mem_insert.mp hd with eq | rest
  · subst d
    change (advance (cut s)).1.1.1 (TiedGrid.pairRec (0,0) site false) = true
    rw [(kept s).1,Function.update_of_ne (by simp [pickupKey,TiedGrid.pairRec,TiedGrid.wayRec])]
    exact ok
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp rest
    change APFMark.Inside.sideAt _ _ j (advance (cut s)).2 = true
    rw [(kept s).2]
    exact ok

theorem bits (s : StQ gTwo) :
    (advance (cut s)).1.1.1 pickupKey = true ∧
    (advance (cut s)).1.1.1 detectorKey = s.1.1.1 detectorKey := by
  have ne : detectorKey ≠ pickupKey := by decide
  rw [(kept s).1,Function.update_self,Function.update_of_ne ne]
  exact ⟨rfl,rfl⟩

private theorem spent (k : Fin 2) (old : charge (Knock132.wholeWord k) = Dispatch.keys) :
    charge (whole k) = insert pickupAddr Dispatch.keys := by
  rw [whole,charge_append,charge_append,old,Receiver148.charges.1,alignCost,
    Finset.union_empty,Finset.union_comm,Finset.singleton_union]

/-- From the same actually reached cut one can simply finish the clock. The complete
B06 task is still served, the detector remains blank, and the pickup is retained. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) (L : LinksQ)
    (opens : runsQO pick (reached 8 (liftRoom L (served k)))) :
    let x := liftRoom L (start site b Pair083.named83)
    let s := liftRoom L (served k)
    let y := advance (cut s)
    let p := Knock132.wholeWord k
    HeldGrid138.OriginalRun C hr b k ∧
    Executes stepQO p x s ∧ InClassQO C gTwo x ⟨gTwo,p⟩ ∧
    Executes stepQO (p.append toCut) x (cut s) ∧ Executes stepQO align (cut s) y ∧
    Executes stepQO (whole k) x y ∧ Return.satisfies C hr (y.1.1,y.2) ∧
    y.1.1.1 pickupKey = true ∧ y.1.1.1 detectorKey = false ∧
    charge (whole k) = insert pickupAddr Dispatch.keys ∧
    (∀ ε : NNReal, Price086.bill86 ε (whole k) = 4 * ε) ∧
    (InClassQO C gTwo x ⟨gTwo,whole k⟩ ↔ 4 ≤ cap C gTwo) ∧
    ∀ {h : Ctx} (u : Word Fr gTwo h), InClassQO C gTwo x ⟨h,(whole k).append u⟩ ↔
      (∃ z, Executes stepQO u y z) ∧ calibration gTwo (insert pickupAddr Dispatch.keys ∪ charge u) ≤ cap C gTwo := by
  intro x s y p
  obtain ⟨service,allLinks⟩ := TrialField140.named C hc hr b k
  obtain ⟨first,ad,_⟩ := allLinks L
  have facts := service
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,task,_,old,_,_⟩ := facts
  have mid := Receiver148.reaches s opens
  have tail := alignRun (cut s)
  have early : Executes stepQO (p.append toCut) x (cut s) :=
    (executes_append stepQO _ _ _ _).mpr ⟨s,first,mid⟩
  have run : Executes stepQO (whole k) x y :=
    (executes_append stepQO p (toCut.append align) _ _).mpr
      ⟨s,first,(executes_append stepQO _ _ _ _).mpr ⟨cut s,mid,tail⟩⟩
  have keys := spent k old
  have blank : s.1.1.1 detectorKey = false := rfl
  refine ⟨service,first,ad,early,tail,run,retainedTask C hr s task,(bits s).1,
    (bits s).2.trans blank,keys,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge (whole k)) = 4 * ε
    rw [keys,Receiver148.costs.1,mul_comm]
  · change ((∃ z, Executes stepQO (whole k) x z) ∧ calibration gTwo (charge (whole k)) ≤ _) ↔ _
    rw [keys,Receiver148.costs.1]
    exact and_iff_right ⟨y,run⟩
  · intro h u
    simpa only [keys] using Trial142.suffix C (whole k) run u

end Seeker.Bypass148
