/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 139
name: APFSeeker_two_closed_link_fields_with_one_turn_sense_disagree_on_unique_square_incidence
title: Two explicit fields on the supplied grid meet cube closure and the same turn-hand test
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 139 at 87a9ab9d8ee7f31488adacdef21f203220aca9e7; original declarations in Incidence139; Builder pass 608, section 3.
statement: Two explicit fields on the supplied grid meet cube closure and the same turn-hand test. Only the sparse field satisfies the exact K3 incidence.
-/
import Definitions.Def_APFSeeker_OrientedSquareFluxAndTwoLinkFields

set_option autoImplicit false

namespace Seeker.Incidence139

open APFPaper6.TurnRule3 (V3)
open APFPaper6.MarkGrid (ahead)
open APFOne.SibsFluxClosure (LinksQ loopCount)
open APFOne.TubesInSpace (corner3 K3 closure up)
open APFOne.TilingUnderH (K tubeArray corner the_tube_array_meets_K)

theorem bothSenses (L : LinksQ) (a b : Fin 3) (p : V3) :
    loopCount L b a p = -loopCount L a b p := by
  unfold loopCount
  abel

theorem denseFlux (n : Fin 3) (p : Place) :
    squareFlux dense n p = if n = 2 then 1 else 0 := by
  fin_cases n <;> simp [squareFlux, dense, loopCount, ahead]

theorem sparseFlux (n : Fin 3) (p : Place) :
    squareFlux sparse n p = if n = 2 ∧ p.1 % 2 = 0 ∧ p.2.1 % 2 = 0 then 1 else 0 := by
  rcases p with ⟨x,y,z⟩
  fin_cases n
  · simp [squareFlux, sparse, loopCount, ahead]
  · simp [squareFlux, sparse, loopCount, ahead]
  · by_cases hy : y % 2 = 0
    · by_cases hx : x % 2 = 0
      · have eq : (x + 1 + 1) / 2 = (x + 1) / 2 + 1 := by omega
        simp [squareFlux, sparse, loopCount, ahead, hx, hy, eq]
      · have eq : (x + 1 + 1) / 2 = (x + 1) / 2 := by omega
        simp [squareFlux, sparse, loopCount, ahead, hx, hy, eq]
    · simp [squareFlux, sparse, loopCount, ahead, hy]

theorem denseClosed : closure (squareFlux dense) := by
  intro p
  simp [denseFlux]

theorem sparseClosed : closure (squareFlux sparse) := by
  intro p
  simp [sparseFlux, up]

/-- All four corners' lower-square choices in the xy plane are nonzero and have
    the same hand. There are no transverse nonzero squares. -/
theorem denseIncidences (p : Place) (n : Fin 3) (c : Place) :
    squareFlux dense n c ≠ 0 ∧ corner3 p n c ↔
      n = 2 ∧ c.2.2 = p.2.2 ∧
      (c.1 = p.1 ∨ c.1 = p.1 - 1) ∧ (c.2.1 = p.2.1 ∨ c.2.1 = p.2.1 - 1) := by
  have diff (i j : ℤ) : (i - j = 0 ∨ i - j = 1) ↔ (j = i ∨ j = i - 1) := by omega
  fin_cases n
  · simp [denseFlux]
  · simp [denseFlux]
  · have nz : (1 : ZMod 4) ≠ 0 := by decide
    simp [denseFlux, corner3, nz, diff, eq_comm]

theorem denseFailsK3 : ¬ K3 (squareFlux dense) := by
  intro h
  obtain ⟨pos, _, unique⟩ := h (0,0,0)
  have a := unique ((2 : Fin 3),(0,0,0))
    ((denseIncidences _ _ _).mpr (by decide))
  have b := unique ((2 : Fin 3),(-1,0,0))
    ((denseIncidences _ _ _).mpr (by decide))
  exact (by decide : ((2 : Fin 3),((0,0,0) : Place)) ≠ (2,(-1,0,0))) (a.trans b.symm)

theorem sparseAt (p : Place) (n : Fin 3) (c : Place) :
    squareFlux sparse n c ≠ 0 ∧ corner3 p n c ↔
      n = 2 ∧ (c.1,c.2.1) ∈ tubeArray (0,0) ∧
      corner (p.1,p.2.1) (c.1,c.2.1) ∧ c.2.2 = p.2.2 := by
  fin_cases n
  · simp [sparseFlux]
  · simp [sparseFlux]
  · have nz : (1 : ZMod 4) ≠ 0 := by decide
    by_cases hx : c.1 % 2 = 0 <;> by_cases hy : c.2.1 % 2 = 0 <;>
      simp [sparseFlux, corner3, tubeArray, corner, hx, hy, nz, eq_comm, and_assoc, and_comm] <;>
      omega

theorem sparseMeetsK3 : K3 (squareFlux sparse) := by
  intro p
  obtain ⟨s, ⟨hs, hc⟩, unique⟩ := the_tube_array_meets_K (0,0) (p.1,p.2.1)
  refine ⟨(2,(s.1,s.2,p.2.2)), (sparseAt _ _ _).mpr ⟨rfl,hs,hc,rfl⟩, ?_⟩
  rintro ⟨n,x,y,z⟩ hw
  obtain ⟨rfl, mem, cr, rfl⟩ := (sparseAt _ _ _).mp hw
  have xy := unique (x,y) ⟨mem, cr⟩
  simpa using congrArg (fun v : ℤ × ℤ => ((2 : Fin 3),(v.1,v.2,p.2.2))) xy

/-- If “meeting” means two nonzero elementary square circuits through the same
    place, K3 equates those circuits, including their normal and lower corner. -/
theorem meetingForcesSame {f : Fin 3 → Place → ZMod 4} (hk : K3 f)
    (v : Place) (a b : Fin 3 × Place)
    (ha : f a.1 a.2 ≠ 0 ∧ corner3 v a.1 a.2)
    (hb : f b.1 b.2 ≠ 0 ∧ corner3 v b.1 b.2) : a = b := by
  obtain ⟨_, _, h⟩ := hk v
  exact (h a ha).trans (h b hb).symm

/-- Quarter-turn link vocabulary, common loop hand and native cube closure permit
    both answers to the exact K3 test. Neither world is built from bare S1–S3. -/
theorem incidentControl :
    closure (squareFlux dense) ∧ closure (squareFlux sparse) ∧
    (∀ n p, squareFlux dense n p = 0 ∨ squareFlux dense n p = 1) ∧
    (∀ n p, squareFlux sparse n p = 0 ∨ squareFlux sparse n p = 1) ∧
    ¬ K3 (squareFlux dense) ∧ K3 (squareFlux sparse) := by
  refine ⟨denseClosed, sparseClosed, ?_, ?_, denseFailsK3, sparseMeetsK3⟩
  · intro n p; rw [denseFlux]; split <;> simp
  · intro n p; rw [sparseFlux]; split <;> simp

end Seeker.Incidence139
