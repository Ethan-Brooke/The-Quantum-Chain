/-
APF Foundation Ledger — private research, Seeker 306
name: APFSeeker_agreement_on_three_reached_rooms_forces_a_common_output_ring
title: Three joint tests force all four ways of the second input ring to remain together
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, R154/159/202, B01, B06, master c6070f7 rows 610–612 and 2279.
statement: Three joint tests force all four ways of the second input ring to remain together. This tests permutations on the two-ring ways at the selected original receiver. No general realization or classification of native holds is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_two_joint_sums_differing_by_one_way_can_agree_only_on_the_changed_ring
import Theorems.Thm_APFSeeker_the_three_tests_use_the_four_actual_arrivals_of_the_accepted_family

set_option autoImplicit false

namespace Seeker.Joint306
open APFPaper1.Continuation APFOne APFOne.OccupiedFlight
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Ports094 (signs94)
open Seeker.Groups097 (entry97 group97 family97)
open Seeker.Kin097 (testedAt97)
open Seeker.Dispatch (keys Room)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Five097 (packed97)
open Seeker.HeldEnd097 (sourceFamily97 reading97)
open Seeker.Builder515 (rep97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

private theorem separated {x y : W} (place : x.1 = y.1)
    (h : atom x = atom y) : x = y := by
  have e := congrFun h x.1
  rw [atom,atom,if_pos rfl,if_pos place.symm] at e
  refine Prod.ext place ?_
  have inj : ∀ d e : D, signs94 d = signs94 e → d = e := by decide
  exact inj _ _ e

theorem togetherRing (p : Move) (h : three p) :
    ∀ y, (p (1,y)).1 = (p (1,north)).1 := by
  obtain ⟨u,hu⟩ := phase p north east h.1.symm
  obtain ⟨v,hv⟩ := phase p north west h.2
  rw [four,four] at hu hv
  let k := atom (p (0,north)) + atom (p (0,south))
  let a := p (1,east)
  let b := p (1,north)
  let c := p (1,west)
  let d := p (1,south)
  change u • (k + atom a + atom b) = k + atom b + atom c at hu
  change v • (k + atom c + atom d) = k + atom b + atom c at hv
  rw [add_right_comm k (atom a)] at hu
  rw [add_right_comm k (atom b)] at hv
  have ne : c ≠ a := p.injective.ne (by decide)
  obtain ⟨ca,z⟩ := changeRing (p (0,north)) (p (0,south)) b c a ne u hu
  obtain ⟨bd,t⟩ := changeRing (p (0,north)) (p (0,south)) c b d (p.injective.ne (by decide)) v hv
  have cb : c.1 = b.1 := by
    by_contra no
    have vanish : k + atom b + atom c = 0 := by
      funext i
      by_cases hi : c.1 = i
      · rw [add_right_comm]
        exact t i (fun hb => no (hi.trans hb.symm))
      · exact z i hi
    have other : k + atom b + atom a = 0 := by
      simpa using congrArg (fun z : Vec 2 => u⁻¹ • z) (hu.trans vanish)
    exact ne (separated ca (add_left_cancel (vanish.trans other.symm)))
  rintro ⟨_ | _, _ | _⟩
  · exact ca.symm.trans cb
  · exact bd.symm
  · rfl
  · exact cb

end Seeker.Joint306
