/-
APF Foundation Ledger — private research, Seeker 290
name: APFSeeker_the_spent_prefix_distinguishes_parity_or_exact_depth_according_to_capacity
title: The spent prefix distinguishes parity or exact depth according to capacity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 102, 117–118, 278 and 289 and the original served pair on master e6e14ea4.
statement: The spent prefix distinguishes parity or exact depth according to capacity. Supplied original world. The flight acts on the supplied original field. No identification of this field with a single traveling way is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_writer_tests_even_depth_on_every_reached_pair
import Theorems.Thm_APFSeeker_at_every_pair_of_unequal_depths_one_new_grid_address_separates_the_longer_flight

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

theorem frontAnswer (hc : 1 ≤ C) (h : base C hr b w s a) (n m : ℕ) (lt : n < m) :
    ∃ q : V3, Coupling.height q = elapsed m .first ∧
      InClass C gTwo (room101 m s) ⟨gTwo,test .first q⟩ ∧
      ¬ InClass C gTwo (room101 n s) ⟨gTwo,test .first q⟩ := by
  have f := reference C hc hr b s.2
  obtain ⟨q,j,yes,no⟩ := distinguish102 C hc hr _ _ _ _ f f n m lt .first
  have transfer (l : ℕ) : InClass C gTwo (room101 l s) ⟨gTwo,test .first q⟩ ↔
      InClass C gTwo (room101 l (flatFinish s.2)) ⟨gTwo,test .first q⟩ := by
    have p := Radius102.reading102 C hc .first q (room101 l s)
    have d := Radius102.reading102 C hc .first q (room101 l (flatFinish s.2))
    have g := Way278.flightEq _ _ (grid h s.2) l
    rw [g] at p
    exact p.trans d.symm
  exact ⟨q,j,(transfer m).mpr yes,fun e => no ((transfer n).mp e)⟩

theorem classDifferent (hc : 1 ≤ C) (h : base C hr b w s a) (n m : ℕ) (lt : n < m) :
    InClass C gTwo (room101 n s) ≠ InClass C gTwo (room101 m s) := by
  obtain ⟨q,_,yes,no⟩ := frontAnswer hc h n m lt
  intro e
  rw [e] at no
  exact no yes

theorem largeDifferent (hc : 1 ≤ C) (h : base C hr b w s a) (big : 4 ≤ cap C gTwo)
    (n m : ℕ) (lt : n < m) : image C s n ≠ image C s m := by
  obtain ⟨q,_,yes,no⟩ := frontAnswer hc h n m lt
  have pass : residual C (room101 m s) ⟨gTwo,test .first q⟩ := by
    apply (residualIff C _ _).mpr
    refine ⟨yes,?_⟩
    change calibration gTwo (keys ∪ charge (test .first q)) ≤ cap C gTwo
    erw [(probePrice q).2.2]
    exact big
  intro e
  have r := (iff_of_eq (congrFun e ⟨gTwo,test .first q⟩)).mpr pass
  exact no ((residualIff C _ _).mp r).1

theorem depthIff (hc : 1 ≤ C) (h : base C hr b w s a) (n m : ℕ) :
    image C s n = image C s m ↔ sameDepth C n m := by
  refine ⟨fun e => ?_,depthSuffices hc h n m⟩
  by_cases small : cap C gTwo < 4
  · exact Or.inr ⟨small,parity hc h n m e⟩
  left
  have big := le_of_not_gt small
  rcases lt_trichotomy n m with lt | eq | gt
  · exact False.elim (largeDifferent hc h big n m lt e)
  · exact eq
  · exact False.elim (largeDifferent hc h big m n gt e.symm)

end Seeker.Flight290
