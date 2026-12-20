/-
APF Foundation Ledger — private research, Seeker 290
name: APFSeeker_the_unfinished_lap_runs_on_the_original_three_keys_and_charges_every_later_suffix
title: The unfinished lap runs on the original three keys and charges every later suffix
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 102, 117–118, 278 and 289 and the original served pair on master e6e14ea4.
statement: The unfinished lap runs on the original three keys and charges every later suffix. Supplied original world. The flight acts on the supplied original field. No identification of this field with a single traveling way is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_same_paid_comparison_holds_inside_each_lap_with_the_entire_prefix_charged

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

open Seeker.TickOrbit101 (Offset clock pre placed)

/-- Replay the three short prefixes of TickOrbit101 on the actual input. -/
theorem partialRun (o : Offset) (x : Room) :
    Executes step (pre o) x (placed o x) ∧ charge (pre o) = ∅ := by
  constructor
  · cases o with
    | first => rfl
    | second => exact ⟨_,⟨trivial,rfl⟩,rfl⟩
    | third => exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  · cases o <;> simp [pre,TickOrbit101.tick,Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf]

theorem paidCut (h : base C hr b w s a) (n : ℕ) (o : Offset) :
    let p := (w.append (laps101 n)).append (pre o)
    let y := placed o (room101 n s)
    Executes step p (launch b) y ∧ InClass C gTwo (launch b) ⟨clock o,p⟩ ∧
    charge p = keys ∧ (∀ ε : NNReal, ε * calibration gTwo (charge p) = 3*ε) ∧
    ∀ u : WordFrom Fr (clock o), atClock C b w n o u ↔
      (∃ v, Executes step u.2 y v) ∧ calibration gTwo (keys ∪ charge u.2) ≤ cap C gTwo := by
  intro p y
  have k := reach h n
  obtain ⟨go,free⟩ := partialRun o (room101 n s)
  have exec : Executes step p (launch b) y :=
    (executes_append step _ _ _ _).mpr ⟨_,k.1.1,go⟩
  have paid : charge p = keys := by
    unfold p
    rw [charge_append,k.1.2.2.2.1,free,Finset.union_empty]
  refine ⟨exec,⟨⟨y,exec⟩,?_⟩,paid,?_,?_⟩
  · change calibration gTwo (charge p) ≤ cap C gTwo
    rw [paid]
    exact price h.1
  · intro ε
    rw [paid,← k.1.2.2.2.1]
    exact k.1.2.2.2.2.1 ε
  · intro u
    rw [before h n o u]
    change ((∃ v, Executes step ((pre o).append u.2) (room101 n s) v) ∧
      calibration gTwo (keys ∪ charge ((pre o).append u.2)) ≤ _) ↔ _
    rw [charge_append,free,Finset.empty_union]
    apply and_congr_left
    intro _
    constructor
    · rintro ⟨v,f⟩
      obtain ⟨r,e,d⟩ := (executes_append step _ _ _ _).mp f
      have eq : r = y := (Pair083.reached83 _ e).symm.trans (Pair083.reached83 _ go)
      exact ⟨v,eq ▸ d⟩
    · rintro ⟨v,d⟩
      exact ⟨v,(executes_append step _ _ _ _).mpr ⟨_,go,d⟩⟩

end Seeker.Flight290
