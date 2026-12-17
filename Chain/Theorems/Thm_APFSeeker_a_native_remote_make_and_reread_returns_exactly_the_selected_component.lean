/-
APF Foundation Ledger — private research, Seeker 211
name: APFSeeker_a_native_remote_make_and_reread_returns_exactly_the_selected_component
title: The two alternative remote makes return different nonzero readings to the same opposed writer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–210. Original APFOne fragment semantics.
statement: The two alternative remote makes return different nonzero readings to the same opposed writer. Scope is the specified field readings in the original supplied world and the priced native words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_fourth_tick_cells_carry_the_full_signed_sum_in_the_native_field
import Theorems.Thm_APFSeeker_an_isolated_remote_cell_gives_the_exact_return_matrix_on_both_rows

set_option autoImplicit false
namespace Seeker.Relay211
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madePairF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.CornerScalar (field joint num)
open APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Mirror209
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Orbit101 (room101 laps101 lapRun101 lapCharge101)
open Seeker.Trial150 (launch Complete)
open Seeker.Return (satisfies)
open Seeker.Before117 (mirror reflectAt)
open Seeker.Lineage091 (move91 flightWord91)
noncomputable section

open APFPaper6.TwoWaysGrid (madeSecondF)
open APFPaper6.TwoWays (gainSecond)

theorem onlyRow (p : V3) (ne : p ≠ site) : ∀ q, six impulse p q = zeroJ := by
  have fix (F : JField) (k : Fin 3) (a : ∀ q, F p q = zeroJ) :
      ∀ q, tickSecond k F p q = zeroJ := by
    intro q
    simp [tickSecond,tickField,a,zeroJ,relay]
  have h (F : JField) (a : ∀ q, F p q = zeroJ) : ∀ q, fly F p q = zeroJ :=
    fix _ 0 (fix _ 2 (fix _ 1 a))
  exact h _ (h _ (by intro q; simp [impulse,onlyAtJ,ne]))

theorem fieldAtSix : (room101 2 served).1.2 = six (seed origin) := by
  change six served.1.2 = _
  rw [ground]
  rfl

theorem successful (s : Bool) : Executes step (keepSide s) (room101 2 served) (picked s) := by
  refine (executes_append step _ _ _ _).mpr ⟨picked s,⟨_,⟨?_,rfl⟩,rfl⟩,⟨_,⟨?_,rfl⟩,rfl⟩⟩
  · change ∃ p, TwoWays.secondOpen s ((room101 2 served).1.2 p far)
    refine ⟨site,?_⟩
    rw [fieldAtSix,remote]
    cases s <;> simp [TwoWays.secondOpen,MarkWorld.SideOpen,rowsOf,swapScale,origin]
  · change Function.update served.1.1 (TiedGrid.wayRec false (0,0) far s) true
      (TiedGrid.wayRec false (0,0) far s) = true
    exact Function.update_self _ _ _

theorem selected (s : Bool) : (picked s).1.2 =
    onlyAtJ site far (gainSecond s (rowsOf swapScale origin)) := by
  change madeSecondF far s (room101 2 served).1.2 = _
  rw [fieldAtSix]
  funext p q
  by_cases e : q = far
  · subst q
    by_cases h : p = site
    · subst p
      simp [madeSecondF,onlyAtJ,remote]
    change madeSecondF far s (six impulse) p far = _
    cases s <;> simp [madeSecondF,onlyRow p h,onlyAtJ,h,gainSecond,MarkWorld.partOn,zeroJ]
  simp [madeSecondF,onlyAtJ,e]

theorem arrive (s : Bool) : (room101 2 (picked s)).1.2 site site =
    if s then (⟨0,0,0,-16⟩,⟨0,0,0,0⟩) else (⟨0,0,0,0⟩,⟨0,16,0,0⟩) := by
  change six (picked s).1.2 site site = _
  rw [selected,back]
  cases s <;> decide

theorem remakeSide (s : Bool) : Executes step Profile210.old (room101 2 (picked s)) (remade s) := by
  refine ⟨_,⟨?_,rfl⟩,rfl⟩
  change gainPair false ((room101 2 (picked s)).1.2 site site) ≠ zeroJ
  rw [arrive]
  cases s <;> simp [gainPair,zeroJ]

theorem afterWrite (s : Bool) : (remade s).1.2 site site = (room101 2 (picked s)).1.2 site site := by
  change (onlyAtJ site site (gainPair false ((room101 2 (picked s)).1.2 site site))) site site = _
  rw [arrive]
  cases s <;> simp [onlyAtJ,gainPair]
end

end Seeker.Relay211
