/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_the_edge_pairs_statements_for_original_field_and_joint_readings
title: Edge pairs in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, EdgePairs141.lean and its original source and build records.
statement: A vertical pair shares a loop exactly when one incident square is turned.
-/
import Definitions.Def_APFSeeker_TheEdgePairsForOriginalFieldAndJointReadings

set_option autoImplicit false

namespace Seeker.EdgePairs141

open APFOne.TilingUnderH APFOccupant.LocalHalfTurn APFOccupant.OneRound

private theorem corners (q v : Point) (h : corner v q) :
    v = q ∨ v = east q ∨ v = north q ∨ v = far q := by
  rcases q with ⟨a,b⟩
  rcases v with ⟨c,d⟩
  simp only [corner] at h
  simp only [east,north,far,Prod.mk.injEq]
  omega

private theorem turns (q : Point) :
    halfAbout q q = far q ∧ halfAbout q (east q) = north q ∧
    halfAbout q (north q) = east q ∧ halfAbout q (far q) = q := by
  rcases q with ⟨a,b⟩
  simp only [east,north,far,halfAbout,Prod.mk.injEq]
  omega

private theorem sameComm (S : Set Point) (v w : Point) :
    SameLoop S v w ↔ SameLoop S w v := by
  constructor <;> rintro ⟨s,hs,a,b⟩ <;> exact ⟨s,hs,b,a⟩

/-- These tests hold for every set of squares, even in the absence of coverage. -/
theorem diagonals (S : Set Point) : Diagonals S := by
  intro q
  obtain ⟨a,b,c,d⟩ := turns q
  rw [a,b,c,d]
  exact ⟨sameComm S _ _,sameComm S _ _⟩

/-- Existence of a covering square at each place suffices; uniqueness is unused. -/
theorem iffEdges (S : Set Point) (cover : ∀ v, ∃ s ∈ S, corner v s) :
    KeptByEachSquaresHalfTurn S ↔ OppositeEdges S := by
  constructor
  · intro h q
    have bl : corner q q := by simp [corner]
    have br : corner (east q) q := by simp [corner,east]
    have tl : corner (north q) q := by simp [corner,north]
    obtain ⟨a,b,c,_⟩ := turns q
    have horizontal := h q q (east q) bl br
    have vertical := h q q (north q) bl tl
    rw [a,b] at horizontal
    rw [a,c] at vertical
    exact ⟨horizontal.trans (sameComm S _ _),vertical.trans (sameComm S _ _)⟩
  · intro edges q v w hv hw
    obtain ⟨horiz,vert⟩ := edges q
    have self (p : Point) : SameLoop S p p := by
      obtain ⟨s,hs,hp⟩ := cover p
      exact ⟨s,hs,hp,hp⟩
    obtain ⟨a,b,c,d⟩ := turns q
    have H := horiz.trans (sameComm S (north q) (far q))
    have V := vert.trans (sameComm S (east q) (far q))
    have H' := ((sameComm S (east q) q).trans horiz)
    have V' := ((sameComm S (north q) q).trans vert)
    rcases corners q v hv with rfl | rfl | rfl | rfl <;>
      rcases corners _ w hw with rfl | rfl | rfl | rfl <;>
      simp only [a,b,c,d]
    all_goals first
      | exact iff_of_true (self _) (self _)
      | exact sameComm S _ _
      | exact H
      | exact V
      | exact H'
      | exact V'
      | exact H.symm
      | exact V.symm
      | exact H'.symm
      | exact V'.symm

theorem underK (S : Set Point) (hK : K S) :
    KeptByEachSquaresHalfTurn S ↔ OppositeEdges S :=
  iffEdges S fun v => (hK v).exists

theorem tubeIffEdges (S : Set Point) (hK : K S) :
    (∃ c, S = tubeArray c) ↔ OppositeEdges S :=
  (the_local_half_turns_hold_just_where_the_world_is_a_tube_array S hK).symm.trans
    (underK S hK)

/-- A horizontal pair shares a loop exactly when one incident square is turned. -/
theorem horizontalSource (S : Set Point) (x y : ℤ) :
    SameLoop S (x,y) (x+1,y) ↔ (x,y) ∈ S ∨ (x,y-1) ∈ S := by
  constructor
  · rintro ⟨⟨u,v⟩,hs,ha,hb⟩
    have hsquare : (u,v) = (x,y) ∨ (u,v) = (x,y-1) := by
      simp only [corner] at ha hb
      simp only [Prod.mk.injEq]
      omega
    rcases hsquare with h | h
    · exact Or.inl (h ▸ hs)
    · exact Or.inr (h ▸ hs)
  · rintro (hs | hs)
    · exact ⟨(x,y), hs, by simp [corner], by simp [corner]⟩
    · exact ⟨(x,y-1), hs, by simp only [corner]; omega, by simp only [corner]; omega⟩

/-- A vertical pair shares a loop exactly when one incident square is turned. -/
theorem verticalSource (S : Set Point) (x y : ℤ) :
    SameLoop S (x,y) (x,y+1) ↔ (x,y) ∈ S ∨ (x-1,y) ∈ S := by
  constructor
  · rintro ⟨⟨u,v⟩,hs,ha,hb⟩
    have hsquare : (u,v) = (x,y) ∨ (u,v) = (x-1,y) := by
      simp only [corner] at ha hb
      simp only [Prod.mk.injEq]
      omega
    rcases hsquare with h | h
    · exact Or.inl (h ▸ hs)
    · exact Or.inr (h ▸ hs)
  · rintro (hs | hs)
    · exact ⟨(x,y), hs, by simp [corner], by simp [corner]⟩
    · exact ⟨(x-1,y), hs, by simp only [corner]; omega, by simp only [corner]; omega⟩

theorem diagonalsDoNotSuffice :
    K shearedTiling ∧ Diagonals shearedTiling ∧ ¬ OppositeEdges shearedTiling := by
  obtain ⟨hk,hn⟩ := the_sheared_tiling_does_not_meet_the_local_condition
  exact ⟨hk,diagonals _,fun e => hn ((underK _ hk).mpr e)⟩

end Seeker.EdgePairs141
