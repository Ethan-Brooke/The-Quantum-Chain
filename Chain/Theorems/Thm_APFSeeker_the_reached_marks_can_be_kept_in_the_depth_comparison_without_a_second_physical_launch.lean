/-
APF Foundation Ledger — private research, Seeker 290
name: APFSeeker_the_reached_marks_can_be_kept_in_the_depth_comparison_without_a_second_physical_launch
title: The reached room agrees with the reference calculation at every depth for that same memory
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 102, 117–118, 278 and 289 and the original served pair on master e6e14ea4.
statement: The reached room agrees with the reference calculation at every depth for that same memory. Supplied original world. The flight acts on the supplied original field. No identification of this field with a single traveling way is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_DepthAndMarksOnTheSamePaidFlight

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

theorem price (h : served C hr b w s a) : calibration gTwo keys ≤ cap C gTwo := by
  have j := h.1.2.1.2
  change calibration gTwo (charge w) ≤ cap C gTwo at j
  rw [h.1.2.2.2.1] at j
  exact j

theorem reach (h : base C hr b w s a) (n : ℕ) :
    served C hr b (w.append (laps101 n)) (room101 n s) a := Way278.flyPaid h.1 n

theorem grid (h : base C hr b w s a) (m : Memory) :
    s.1 = (flatFinish m).1 := h.2.trans Way278.homeGrid

theorem refImage (h : base C hr b w s a) (n : ℕ) :
    image C s n = image C (flatFinish s.2) n := by
  apply (Cells151.sameGrid C _ _ (Way278.flightEq _ _ (grid h s.2) n) (price h.1)).2
  constructor
  · intro i
    exact (h.1.2.1 i).trans (Domain089.retainedOwn89 s.2 i).symm
  · intro j
    exact congrArg value (Service097.off97 s.2 j).symm

theorem sameMarks (h : base C hr b w s a) (k : base C hr b v z a) (n : ℕ) :
    image C s n = image C z n := by
  have f := Way278.flightEq _ _ (h.2.trans k.2.symm) n
  exact (Own281.samePhase (reach h n) (reach k n) f).2.2.2.1

theorem laterIff (C : NNReal) (x : Room) (n m : ℕ) (u : WordFrom Fr gTwo) :
    image C x (n+m) u ↔ image C x n ⟨u.1,(laps101 m).append u.2⟩ := by
  unfold image
  rw [← roomAdd101 n m x]
  change _ ↔ (∃ y, Executes step ((laps101 m).append u.2) (room101 n x) y) ∧
    calibration gTwo (keys ∪ charge ((laps101 m).append u.2)) ≤ cap C gTwo
  rw [charge_append,lapCharge101,Finset.empty_union]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨y,e⟩
    exact ⟨y,(executes_append step _ _ _ _).mpr ⟨_,lapRun101 m _,e⟩⟩
  · rintro ⟨y,e⟩
    obtain ⟨r,p,q⟩ := (executes_append step _ _ _ _).mp e
    have f := (Pair083.reached83 _ p).symm.trans (Pair083.reached83 _ (lapRun101 m _))
    exact ⟨y,f ▸ q⟩

theorem later {x y : Room} {n m : ℕ} (h : image C x n = image C y m) (k : ℕ) :
    image C x (n+k) = image C y (m+k) := by
  funext u
  exact propext ((laterIff C x n k u).trans
    ((iff_of_eq (congrFun h _)).trans (laterIff C y m k u).symm))

end Seeker.Flight290
