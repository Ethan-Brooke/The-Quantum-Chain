/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-17; not gated, not reviewed)
name: APFSib_the_corner_turn_is_no_hold_of_the_two_rings_it_is_a_quarter_turn_of_one_ring_back_then_that_and_its_heading_turn_superposed_and_twice_it_is_twice_the_heading_turn
title: P8 against P2. The grid's corner turn (the relay) is no hold of the two rings: it doubles the weight, and every
 rearrangement of the four listed outputs keeps it. It is the second ring turned a quarter back, then that and its
 heading turn superposed; taken twice, the corner is twice the heading turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-17 11:52: "yes", to this seat's offer of 11:49: test whether the turn rule's corner
 turn on a two-part number is one of P2's holds on two rings, and search the files for two rings at a place.
status: theorems on supplied definitions: APFPaper6.MarkWorld.relay (the number as laid along the next axis, the one
 world's tick), APFPaper6.TwoWays.quarter (the common knock on a number) and APFPaper6.TurnRule3.weight. A number
 is read in the native placement of APFMark.Inside.numOfTwo: its parts r, x are the first ring's two listed outputs
 (heading 0) and y, z the second ring's (heading 1). The heading turn J is APFOccupant.TwoRings.turnHeadings read on
 those parts: heading 0 to heading 1, heading 1 to heading 0 reversed. D is the second ring turned a quarter back.
 Research under record 196; no count change.
statement: in words.
 1. The heading turn J and the second ring's quarter turn back D each rearrange the four listed outputs, each turned
    over or not, and each keeps the common knock and the weight. So does the relay keep the common knock.
 2. The relay is D followed by the superposition of doing nothing and J: relay q = D q + J (D q).
 3. The corner taken twice: with R q = q + J q, R (R q) = 2 J q. The corner is a square root of the heading turn, up
    to the factor the grid keeps.
 4. The relay doubles the weight. Every rearrangement of the four listed outputs, each turned over or not, keeps the
    weight. So no such rearrangement is the relay: the corner turn is no hold in P2's sense.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged. Reading P2's "rearranges the listed outputs
 of its held rings, each turned over or not" as a signed permutation of numOfTwo's four parts is this seat's reading.
-/
import Definitions.Def_APFPaper6_TwoWaysAtAPlace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false

namespace APFSib.TheCornerAndTheHolds

open APFPaper6.TurnRule3

/-- 1. The heading turn and the second ring's quarter turn back keep the common knock and the weight; the relay keeps
the common knock. -/
theorem the_heading_turn_and_one_rings_quarter_turn_back_keep_the_common_knock_and_the_weight
    (J D : Num4 → Num4) (hJ : ∀ q : Num4, J q = ⟨-q.y, -q.z, q.r, q.x⟩)
    (hD : ∀ q : Num4, D q = ⟨q.r, q.x, q.z, -q.y⟩) (q : Num4) :
    J (APFPaper6.TwoWays.quarter q) = APFPaper6.TwoWays.quarter (J q) ∧
    D (APFPaper6.TwoWays.quarter q) = APFPaper6.TwoWays.quarter (D q) ∧
    APFPaper6.MarkWorld.relay (APFPaper6.TwoWays.quarter q) =
      APFPaper6.TwoWays.quarter (APFPaper6.MarkWorld.relay q) ∧
    weight (J q) = weight q ∧ weight (D q) = weight q := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hJ, hJ]; ext <;> simp [APFPaper6.TwoWays.quarter]
  · rw [hD, hD]; ext <;> simp [APFPaper6.TwoWays.quarter]
  · simp only [APFPaper6.MarkWorld.relay, APFPaper6.TwoWays.quarter]; ext <;> dsimp only <;> ring
  · rw [hJ]; simp only [weight]; ring
  · rw [hD]; simp only [weight]; ring

/-- 2. The relay is the second ring turned a quarter back, then that and its heading turn superposed. -/
theorem the_relay_is_one_ring_turned_back_then_that_and_its_heading_turn_superposed
    (J D : Num4 → Num4) (hJ : ∀ q : Num4, J q = ⟨-q.y, -q.z, q.r, q.x⟩)
    (hD : ∀ q : Num4, D q = ⟨q.r, q.x, q.z, -q.y⟩) (q : Num4) :
    APFPaper6.MarkWorld.relay q =
      ⟨(D q).r + (J (D q)).r, (D q).x + (J (D q)).x, (D q).y + (J (D q)).y, (D q).z + (J (D q)).z⟩ := by
  rw [hJ, hD]
  simp only [APFPaper6.MarkWorld.relay]
  ext <;> dsimp only <;> ring

/-- 3. The corner taken twice is twice the heading turn. -/
theorem the_corner_taken_twice_is_twice_the_heading_turn
    (J : Num4 → Num4) (hJ : ∀ q : Num4, J q = ⟨-q.y, -q.z, q.r, q.x⟩) (q s : Num4)
    (hs : s = ⟨q.r + (J q).r, q.x + (J q).x, q.y + (J q).y, q.z + (J q).z⟩) :
    (⟨s.r + (J s).r, s.x + (J s).x, s.y + (J s).y, s.z + (J s).z⟩ : Num4) =
      ⟨2 * (J q).r, 2 * (J q).x, 2 * (J q).y, 2 * (J q).z⟩ := by
  subst hs
  rw [hJ, hJ]
  ext <;> dsimp only <;> ring

/-- 4a. The relay doubles the weight. -/
theorem the_relay_doubles_the_weight (q : Num4) :
    weight (APFPaper6.MarkWorld.relay q) = 2 * weight q := by
  simp only [weight, APFPaper6.MarkWorld.relay]
  ring

/-- 4b. Every rearrangement of the four listed outputs, each turned over or not, keeps the weight. -/
theorem a_rearrangement_of_the_four_outputs_each_turned_over_or_not_keeps_the_weight
    (f : Num4 → Num4) (π : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ) (hs : ∀ i, s i * s i = 1)
    (hf : ∀ (q : Num4) (i : Fin 4),
      (![(f q).r, (f q).x, (f q).y, (f q).z] : Fin 4 → ℤ) i = s i * (![q.r, q.x, q.y, q.z] : Fin 4 → ℤ) (π i))
    (q : Num4) :
    weight (f q) = weight q := by
  have hw : ∀ p : Num4, weight p = ∑ i : Fin 4, ((![p.r, p.x, p.y, p.z] : Fin 4 → ℤ) i) ^ 2 := by
    intro p
    simp [weight, Fin.sum_univ_four]
  rw [hw, hw]
  calc ∑ i : Fin 4, ((![(f q).r, (f q).x, (f q).y, (f q).z] : Fin 4 → ℤ) i) ^ 2
      = ∑ i : Fin 4, ((![q.r, q.x, q.y, q.z] : Fin 4 → ℤ) (π i)) ^ 2 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hf q i]
        have := hs i
        calc (s i * (![q.r, q.x, q.y, q.z] : Fin 4 → ℤ) (π i)) ^ 2
            = (s i * s i) * ((![q.r, q.x, q.y, q.z] : Fin 4 → ℤ) (π i)) ^ 2 := by ring
          _ = ((![q.r, q.x, q.y, q.z] : Fin 4 → ℤ) (π i)) ^ 2 := by rw [this, one_mul]
    _ = ∑ i : Fin 4, ((![q.r, q.x, q.y, q.z] : Fin 4 → ℤ) i) ^ 2 :=
        Equiv.sum_comp π (fun i => ((![q.r, q.x, q.y, q.z] : Fin 4 → ℤ) i) ^ 2)

/-- 4c. So no rearrangement of the four listed outputs, each turned over or not, is the relay. -/
theorem no_rearrangement_of_the_four_outputs_is_the_corner_turn
    (f : Num4 → Num4) (π : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ) (hs : ∀ i, s i * s i = 1)
    (hf : ∀ (q : Num4) (i : Fin 4),
      (![(f q).r, (f q).x, (f q).y, (f q).z] : Fin 4 → ℤ) i = s i * (![q.r, q.x, q.y, q.z] : Fin 4 → ℤ) (π i)) :
    f ≠ APFPaper6.MarkWorld.relay := by
  intro h
  have h1 := a_rearrangement_of_the_four_outputs_each_turned_over_or_not_keeps_the_weight f π s hs hf ⟨1, 0, 0, 0⟩
  rw [h, the_relay_doubles_the_weight] at h1
  simp [weight] at h1

end APFSib.TheCornerAndTheHolds
