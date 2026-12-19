/-
APF Foundation Ledger — private research, Seeker 290
name: APFSeeker_at_every_pair_of_unequal_depths_one_new_grid_address_separates_the_longer_flight
title: At any two different depths one fourth-address probe at the farther front separates the histories
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 102, 117–118, 278 and 289 and the original served pair on master e6e14ea4.
statement: At any two different depths one fourth-address probe at the farther front separates the histories. Supplied original world. The flight acts on the supplied original field. No identification of this field with a single traveling way is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_reached_marks_can_be_kept_in_the_depth_comparison_without_a_second_physical_launch

set_option autoImplicit false

namespace Seeker.Flight290

open LawsOfForm APFPaper1.Continuation APFPaper6
open APFOne APFOne.OccupiedFlight APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101 roomAdd101)
open Seeker.Contact (Memory)
open Seeker.Cells151 (residual residualIff)
open Seeker.Frame194
open Seeker.Reuse116
open Seeker.Radius102 (distinguish102 probeKey test elapsed)
open Seeker.Lineage092 (served92)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w v : LocalWord} {s z : Room}
variable {a d : Pair}

open APFPaper6.TurnRule3 (V3)

/-- Price and preservation for an arbitrary reached three-key prefix, using
the original probe of Radius102 and the place test from Before117. -/
theorem probePrice (q : V3) :
    charge (test .first q) = {probeKey .first q} ∧ probeKey .first q ∉ keys ∧
    calibration gTwo (keys ∪ charge (test .first q)) = 4 := by
  have fresh : probeKey .first q ∉ keys := by
    rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    simp [probeKey,inlE,inrE,TiedGrid.wayRec,TiedGrid.pairRec]
  refine ⟨rfl,fresh,?_⟩
  have old := ServingMotion.exact_bill site
  change (keys.card : NNReal) = 3 at old
  change calibration gTwo (keys ∪ {probeKey .first q}) = 4
  rw [Finset.union_singleton]
  change ((insert (probeKey .first q) keys).card : NNReal) = 4
  rw [Finset.card_insert_of_notMem fresh,Nat.cast_add,old]
  norm_num

theorem probeTask {q : V3} (h : satisfies C hr s)
    (e : Executes step (test .first q) s z) : satisfies C hr z := by
  obtain ⟨_,⟨_,rfl⟩,f⟩ := e
  change _ = z at f
  subst z
  intro t ht
  have ok := h t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val s = true at ok
  change d.val _ = true
  rcases Finset.mem_insert.mp hd with r | r
  · subst d
    change Function.update s.1.1 (TiedGrid.wayRec false (0,0) q true) true
      (TiedGrid.pairRec (0,0) site false) = true
    rw [Function.update_of_ne (by simp [TiedGrid.pairRec,TiedGrid.wayRec])]
    exact ok
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp r
    exact ok

theorem fullProbe (h : served C hr b w s a) (q : V3)
    (yes : InClass C gTwo s ⟨gTwo,test .first q⟩) :
    let p := w.append (test .first q)
    charge p = insert (probeKey .first q) keys ∧
    (∀ ε, bill86 ε p = 4*ε) ∧
    (InClass C gTwo (launch b) ⟨gTwo,p⟩ ↔ 4 ≤ cap C gTwo) ∧
    ∃ y, Executes step p (launch b) y ∧ satisfies C hr y ∧
      ∀ {t : Ctx} (u : Word Fr gTwo t),
        InClass C gTwo (launch b) ⟨t,p.append u⟩ ↔
        (∃ j, Executes step u y j) ∧
          calibration gTwo (insert (probeKey .first q) keys ∪ charge u) ≤ cap C gTwo := by
  have f := h.1.2.2.2.1
  obtain ⟨k,_,d⟩ := probePrice q
  have paid : charge (w.append (test .first q)) = insert (probeKey .first q) keys := by
    erw [charge_append w (test .first q),f,k,Finset.union_singleton]
  obtain ⟨y,exec⟩ := yes.1
  have run := (executes_append step w (test .first q) (launch b) y).mpr ⟨_,h.1.1,exec⟩
  refine ⟨paid,?_,?_,y,run,probeTask h.1.2.2.1 exec,?_⟩
  · intro ε
    change ε * calibration gTwo (charge (w.append (test .first q))) = 4*ε
    erw [charge_append w (test .first q),f,d,mul_comm]
  · erw [h.1.2.2.2.2.2 (test .first q),d]
    exact and_iff_right ⟨y,exec⟩
  · intro t u
    erw [Close124.fitsAfter C _ run u,paid]

end Seeker.Flight290
