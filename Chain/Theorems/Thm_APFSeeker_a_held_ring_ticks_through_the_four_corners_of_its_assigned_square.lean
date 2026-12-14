/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 139
name: APFSeeker_a_held_ring_ticks_through_the_four_corners_of_its_assigned_square
title: The two held bits identify the corners of supplied even square anchors
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 139 at 87a9ab9d8ee7f31488adacdef21f203220aca9e7; original declarations in CircuitPlaces139; Builder pass 608, section 3.
statement: The two held bits identify the corners of supplied even square anchors. The native knock orders them.
-/
import Definitions.Def_APFSeeker_CornersOfHeldRingCopiesOnSquareAnchors

set_option autoImplicit false

namespace Seeker.CircuitPlaces139

open APFPaper5.K1.SideAndRing APFOccupant.HeldRing APFOne.TilingUnderH

private theorem decode (n : ℤ) : n = 2*(n/2) + bit (decide (n % 2 = 1)) := by
  unfold bit
  split <;> rename_i h <;> simp_all <;> omega

private theorem evenBit {n m : ℤ} {a b : Bool} (h : 2*n + bit a = 2*m + bit b) :
    n = m ∧ a = b := by
  cases a <;> cases b <;> simp_all [bit] <;> omega

/-- Once the copies are placed at the even-even anchors, the four held states of each
    copy give precisely the four different corners. This reaches every integer place. -/
theorem uniquePlace : Function.Bijective place := by
  constructor
  · rintro ⟨⟨x,y⟩,a⟩ ⟨⟨x',y'⟩,b⟩ e
    obtain ⟨hx,h3⟩ := evenBit (congrArg Prod.fst e)
    obtain ⟨hy,h7⟩ := evenBit (congrArg Prod.snd e)
    have hab : a = b := Subtype.ext (marks_3_and_7_tell_held_states_apart
      _ _ a.property b.property h3 h7)
    exact Prod.ext (Prod.ext hx hy) hab
  · rintro ⟨x,y⟩
    obtain ⟨z,h,h3,h7⟩ := every_pair_of_outputs_is_met (decide (x % 2 = 1)) (decide (y % 2 = 1))
    refine ⟨((x/2,y/2),⟨z,h⟩), ?_⟩
    exact Prod.ext (by simpa [place,h3] using (decode x).symm)
                   (by simpa [place,h7] using (decode y).symm)

/-- The physical ring's selected knock reads as the oriented successor corner of its square.
    The array determines the anchors. The knock determines the order around one square. -/
theorem nextCorner (p : Grid) (a : Held) :
    place (p, next a) =
      (2*p.1 + 1 - bit (a.val.2 7), 2*p.2 + bit (a.val.2 3)) := by
  obtain ⟨_,h3,h7⟩ := APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter
    _ a.property
  have hc : ∀ b, bit (!b) = 1 - bit b := by decide
  simp [place, next, h3, h7, hc]
  omega

/-- The array's one selected square at each place is literally the master planar K. -/
theorem addressK : K (tubeArray (0,0)) := by
  rintro ⟨x,y⟩
  refine ⟨(2*(x/2),2*(y/2)), ?_, ?_⟩
  · change ((2*(x/2)-0)%2=0 ∧ (2*(y/2)-0)%2=0) ∧
      (x-2*(x/2)=0 ∨ x-2*(x/2)=1) ∧ (y-2*(y/2)=0 ∨ y-2*(y/2)=1)
    omega
  · rintro ⟨u,v⟩ ⟨mem,c⟩
    change (u-0)%2=0 ∧ (v-0)%2=0 at mem
    change (x-u=0 ∨ x-u=1) ∧ (y-v=0 ∨ y-v=1) at c
    exact Prod.ext (by omega) (by omega)

/-- If a trajectory uses only selected squares, it stays on its original one.
    K permits other grid edges but cannot generate travel between selected circuits by itself. -/
theorem alongStays {S : Set Grid} (hK : K S) {a u v : Grid} (ha : a ∈ S)
    (start : corner u a) (path : Relation.ReflTransGen (along S) u v) : corner v a := by
  induction path with
  | refl => exact start
  | tail _ last ih =>
    obtain ⟨b,hb,prev,ends⟩ := last
    have e := (hK _).unique (show a ∈ S ∧ _ from ⟨ha,ih⟩) ⟨hb,prev⟩
    simpa [e] using ends

end Seeker.CircuitPlaces139
