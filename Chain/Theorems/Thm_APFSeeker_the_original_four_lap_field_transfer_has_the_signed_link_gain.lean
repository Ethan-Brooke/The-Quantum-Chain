/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 134
name: APFSeeker_the_original_four_lap_field_transfer_has_the_signed_link_gain
title: Both signed readings are present in the same original four-lap field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 134. Paper 24 Supplement v1.5 and the signed matrix element in apf/recruitment.py, checked on the native Seeker 128 and 130 field definitions.
statement: An arbitrary off-diagonal home field yields the two fixed rows (-32,-96) and (96,-32). When the second input is i times the first, the readouts have the same exact relation. These are mathematical field coordinates.
-/
import Theorems.Thm_APFSeeker_the_two_native_impulse_columns_at_the_three_four_lap_sites
import Theorems.Thm_APFSeeker_the_two_ways_carry_each_native_impulse_to_its_own_four_lap_field
set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TicksBeforePair (site)
namespace Seeker.Field134

theorem decompose (a b c d : ℤ) :
    input a b c d =
      plus (pairF (basis true) (scale a b (basis false)))
        (pairF (basis false) (scale c d (basis true))) := by
  have atHome (s : Bool) : basis s =
      MarkGrid.onlyAt site (if s then ⟨1,0,0,0⟩ else ⟨0,0,1,0⟩) := rfl
  funext p q
  by_cases h : p = site <;> by_cases k : q = site <;>
    simp [input,onlyAtJ,plus,pairF,TwoWays.pairOf,TwoWays.cmul,TwoWays.jadd,nadd,
      zeroJ,scale,atHome,MarkGrid.onlyAt,h,k]

theorem transported (a b c d : ℤ) :
    out (input a b c d) =
      plus (pairF (flight 12 (basis true)) (scale a b (flight 12 (basis false))))
        (pairF (flight 12 (basis false)) (scale c d (flight 12 (basis true)))) := by
  rw [decompose]
  simp only [out,lapsAdd,firstProduct,secondProduct,four,flightScale]

theorem twoPorts (a b c d : ℤ) :
    port (out (input a b c d)) = (-32*a-96*c,-32*b-96*d) ∧
    portI (out (input a b c d)) = (96*a-32*c,96*b-32*d) := by
  rw [transported]
  constructor <;> apply Prod.ext <;>
    simp only [port,portI,plus,pairF,scale,TwoWays.pairOf,TwoWays.cmul,TwoWays.jadd,nadd,
      firstColumns.1,firstColumns.2,secondColumns.1,secondColumns.2,
      thirdColumns.1,thirdColumns.2] <;> ring

theorem encoded (a b : ℤ) :
    port (out (input a b (-b) a)) = (-32*a+96*b,-32*b-96*a) ∧
    portI (out (input a b (-b) a)) = (96*a+32*b,96*b-32*a) := by
  obtain ⟨h,k⟩ := twoPorts a b (-b) a
  rw [h,k]
  constructor <;> apply Prod.ext <;> dsimp <;> ring

end Seeker.Field134
