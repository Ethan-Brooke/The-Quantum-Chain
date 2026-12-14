/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 135
name: APFSeeker_the_two_signed_ports_recover_input_totals_while_one_port_has_an_exact_kernel
title: What one or both signed destination readings recover about their inputs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 135. Original B06 grid and retained marks, Seeker 105 and 134, Paper 24 Supplement v1.5 and Paper 1 whole-word continuation.
statement: One port has indistinguishable distinct decompositions. Together the two mathematical signed readings determine both original Gaussian input totals on the specified off-diagonal field family.
-/
import Theorems.Thm_APFSeeker_the_original_four_lap_field_transfer_has_the_signed_link_gain

set_option autoImplicit false
open Seeker.Field134 (port portI input out)
namespace Seeker.PortOrigins135

theorem singleKernel (a b c d u v : ℤ) :
    port (out (input (a+3*u) (b+3*v) (c-u) (d-v))) = port (out (input a b c d)) ∧
    portI (out (input (a+3*u) (b+3*v) (c-u) (d-v))) =
      ((portI (out (input a b c d))).1+320*u,(portI (out (input a b c d))).2+320*v) := by
  obtain ⟨p,q⟩ := Field134.twoPorts a b c d
  obtain ⟨r,s⟩ := Field134.twoPorts (a+3*u) (b+3*v) (c-u) (d-v)
  rw [p,q,r,s]
  constructor <;> apply Prod.ext <;> dsimp <;> ring

theorem bothDetermine (a b c d a' b' c' d' : ℤ) :
    (port (out (input a b c d)) = port (out (input a' b' c' d')) ∧
      portI (out (input a b c d)) = portI (out (input a' b' c' d'))) ↔
      (a = a' ∧ b = b' ∧ c = c' ∧ d = d') := by
  obtain ⟨p,q⟩ := Field134.twoPorts a b c d
  obtain ⟨r,s⟩ := Field134.twoPorts a' b' c' d'
  rw [p,q,r,s]
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h,k⟩,⟨l,m⟩⟩
    exact ⟨by omega,by omega,by omega,by omega⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

end Seeker.PortOrigins135
