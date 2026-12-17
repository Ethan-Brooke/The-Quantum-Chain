/-
APF Foundation Ledger — private research, Seeker 230
name: APFSeeker_the_relay_and_each_direction_of_a_common_link_act_on_held_families
title: The two outgoing lists and the actual link turns give exactly the native relay and tick
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 562 and 564, APFOccupant.AnyRings, APFSib.Links and Seeker 228.
statement: The two outgoing lists and the actual link turns give exactly the native relay and tick. The links and product preparations are supplied.
note: No lane. No claim that the ring families are installed, that the stored marks supply them or that a counted premise is discharged.
-/
import Theorems.Thm_APFSeeker_a_family_per_heading_turns_by_its_own_knock_and_reads_exactly_the_parity_lattice

set_option autoImplicit false

namespace Seeker.Held230

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid
open APFSib.Links APFOne.Quarter

theorem spinView (a : Cell) : view (spin a) = iTurn (view a) := by
  obtain ⟨u,v⟩ := turnNumber a.1
  obtain ⟨w,x⟩ := turnNumber a.2
  simp [view, spin, iTurn, turnInPlace, qmul, u,v,w,x]

theorem mixView (a : Cell) : view (mix a) = MarkWorld.relay (view a) := by
  obtain ⟨u,v⟩ := turnNumber a.2
  obtain ⟨s,t⟩ := turnNumber (turn a.2)
  obtain ⟨m,n⟩ := turnNumber (turn (turn a.2))
  simp [view, mix, appendNumber, MarkWorld.relay, m,n,s,t,u,v,sub_eq_add_neg]

theorem carryView (a : ZMod 4) (x : Cell) : view (carry a x) = iPow a (view x) := by
  exact (show Function.Semiconj view spin iTurn from spinView).iterate_right a.val x

theorem takeView (k : Fin 3) (L : V3 → ZMod 4) (f : V3 → Cell) (p : V3) :
    view (takeAt k L f p) = tickThrough k L (fun r => view (f r)) p := by
  change trueFrom (view (carry (L (MarkGrid.behind k p)) (mix (f (MarkGrid.behind k p)))))
      (view (carry (-L p) (mix (f (MarkGrid.ahead k p))))) = _
  rw [carryView,carryView,mixView,mixView]
  rfl

theorem cellRange (q : Num4) :
    (∃ a, view a = q) ↔ (2 : ℤ) ∣ q.r - q.x ∧ (2 : ℤ) ∣ q.y - q.z := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨parity a.1, parity a.2⟩
  rintro ⟨h,k⟩
  obtain ⟨a,r,x⟩ := (rangeNumber q.r q.x).mpr h
  obtain ⟨b,y,z⟩ := (rangeNumber q.y q.z).mpr k
  exact ⟨(a,b), Num4.ext r x y z⟩

end Seeker.Held230
