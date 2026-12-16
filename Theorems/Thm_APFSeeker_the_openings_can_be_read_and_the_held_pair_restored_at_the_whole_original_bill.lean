/-
APF Foundation Ledger — private research, Seeker 198
name: APFSeeker_the_openings_can_be_read_and_the_held_pair_restored_at_the_whole_original_bill
title: Both openings can be tested on one display and the ordinary phases restored using the original three keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 501, Seeker 197, the native B06 kept fragment, E4 wires and typed execution.
statement: Both openings can be tested on one display and the ordinary phases restored using the original three keys. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_extra_answers_and_the_relay_outputs_fit_one_physical_display

set_option autoImplicit false

namespace Seeker.Kept198

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFMark.Inside (twoModulators signZ Wire runWire drawCell)
open APFPaper6.TurnRule3 (Num4 weight)
open APFPaper6.MarkWorld (relay SideOpen partOn)
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89)
open Seeker.Interface149 (input eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Frame194 (Pair paired reading served vector)
open Seeker.Relay196 (bank members present reopened recoverWire)
open APFSib.Undoing (famSum)
open APFOne.RelativeRead (eqE)
open Seeker.Split150 (tick)

open Seeker.Drive197
open Seeker.Relay196 (send tap storeWord recoverWord)
open Seeker.Cells151 (residual readCell bit)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem runsWire (f : W) (s : Room) : Executes step (word f) s (applyWire f s) :=
  ⟨_,⟨trivial,rfl⟩,rfl⟩

theorem extend (f : W) (h : Complete C hr b w s) (on : ∀ i, value ((applyWire f s).2.1 i) = true) :
    Complete C hr b (w.append (word f)) (applyWire f s) := by
  refine addRun C hr b _ _ _ _ h (runsWire f s) ?_
    (Series150.keepsTask C hr s (applyWire f s) rfl on h.2.2.1)
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators f)) ∪ ∅ ⊆ keys
  simpa only [Finset.union_empty] using Seeker.Dispatch.wireCost f

theorem showPaid (h : served C hr b w s a) :
    let v := (w.append present).append (word showWire)
    let x := displayed (bank s)
    Complete C hr b v x ∧
    reading x = reading (endRoom s) ∧ both x = openings (bank s) ∧
    ask v x C hr b 3 (openings (bank s)).1 ∧
    ask v x C hr b 7 (openings (bank s)).2 := by
  have on : ∀ i, value ((displayed (bank s)).2.1 i) = true := by
    rw [listedEq]
    exact (Frame194.secondPaid h).2.1
  have done := extend showWire (Relay196.presentPaid h).2 on
  refine ⟨done,ordinary _,flags _,?_,?_⟩
  · rw [← flags]
    exact Cells151.completeRead C hr b _ _ done (.inr 3)
  · rw [← flags]
    exact Cells151.completeRead C hr b _ _ done (.inr 7)

theorem restorePaid (h : served C hr b w s a) {v : LocalWord}
    (d : Complete C hr b v (displayed (bank s))) :
    served C hr b (v.append (word repair)) (repaired (bank s)) (cycle a) := by
  have listed (x : Room) : (repaired x).2.1 = x.2.1 := by
    have same : (repaired x).2.1 = (displayed x).2.1 := by
      funext i
      fin_cases i <;> rfl
    exact same.trans (listedEq x)
  have on : ∀ i, value ((repaired (bank s)).2.1 i) = true := by
    rw [listed]
    exact (Frame194.secondPaid h).2.1
  exact ⟨extend repair d on,on,patch _ _ (law h).2.2⟩

theorem scanBoth (d : Complete C hr b w s) (p : Bool × Bool) (m : Form)
    (hm : s.2.1 0 = m) :
    let probe := Trace150.scan 0 (fun i => if i = 2 then p.1 else p.2) m [2,6]
    (InClass C gTwo (launch b) ⟨gTwo,w.append probe⟩ ↔ both s = p) ∧
    (both s = p → Complete C hr b (w.append probe) s) := by
  let bits : Fin 8 → Bool := fun i => if i = 2 then p.1 else p.2
  have check : (∀ i ∈ ([2,6] : List (Fin 8)), value (s.2.2 (Timed150.j 0 i)) = bits i) ↔
      both s = p := by
    constructor
    · intro e
      exact Prod.ext (e 2 (by decide)) (e 6 (by decide))
    · intro e i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact congrArg Prod.fst e
      · exact congrArg Prod.snd e
  have scan := Trace150.scanIff 0 bits m s hm [2,6]
  have good (eq : both s = p) := addRun C hr b _ _ _ _ d
    ((scan s).mpr ⟨check.mpr eq,rfl⟩) (Trace150.scanCost _ _ _ _) d.2.2.1
  refine ⟨⟨?_,fun e => (good e).2.1⟩,good⟩
  intro yes
  obtain ⟨⟨y,exec⟩,_⟩ := (d.2.2.2.2.2 (Trace150.scan 0 bits m [2,6])).mp yes
  exact check.mp ((scan y).mp exec).1

end Seeker.Kept198
