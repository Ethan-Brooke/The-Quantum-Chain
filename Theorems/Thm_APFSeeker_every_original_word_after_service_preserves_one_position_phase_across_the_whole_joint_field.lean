/-
APF Foundation Ledger — private research, Seeker 215
name: APFSeeker_every_original_word_after_service_preserves_one_position_phase_across_the_whole_joint_field
title: Every executed continuation from the original service satisfies the same position phase rule with one common unit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, APFOne, Dirac walk row 1655, mirror row 1982, Seeker 213 and 214.
statement: Every executed continuation from the original service satisfies the same position phase rule with one common unit. The original supplied trial and the shifted readings are fixed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_quarter_shift_reads_the_spatial_sign_and_tracks_one_native_tick
import Theorems.Thm_APFSeeker_all_three_grid_makes_and_the_common_turn_preserve_the_conjugation_pattern

set_option autoImplicit false
namespace Seeker.Return215
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madeFirstF madeSecondF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Coupling (height)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
noncomputable section

theorem nextSecond (F : JField) (k : Fin 3) (h : native F) : native (tickSecond k F) := by
  obtain ⟨e,c,hc,a⟩ := h
  refine ⟨boxStep F k e,I*c,?_,fieldTick c F k a⟩
  rcases hc with rfl|rfl|rfl|rfl <;> simp [unitFour,I_mul_I]

theorem nextFirst (F : JField) (k : Fin 3) (h : native F) : native (tickFirst k F) := by
  rw [← flipBack (tickFirst k F),swap1]
  exact reverse _ (nextSecond _ k (reverse _ h))

theorem stable {g h : Ctx} (f : Fr g h) (x : St g) (s : native x.1.2) :
    native (act f x).1.2 := by
  cases f with
  | marks _ _ => exact s
  | knockBoth _ => exact turnAll _ s
  | grid _ f =>
    cases f with
    | rd _ _ _ => exact s
    | rdPair _ _ => exact s
    | mk w p b =>
      cases w
      · exact (filtered p b _ s).2.1
      · exact (filtered p b _ s).1
    | mkPair p b => exact (filtered p b _ s).2.2
    | tick1 => exact nextFirst _ _ s
    | tick2 => exact nextSecond _ _ s

theorem follow {g h : Ctx} {x : St g} {y : St h} (w : Word Fr g h)
    (e : Executes step w x y) (s : native x.1.2) : native y.1.2 := by
  induction w with
  | nil _ => cases e; exact s
  | cons f _ ih =>
    obtain ⟨_,⟨_,rfl⟩,tail⟩ := e
    exact ih tail (stable f _ s)

theorem original : native served.1.2 := by
  classical
  rw [ground]
  refine ⟨⟨{site},?_⟩,1,Or.inl rfl,?_⟩
  · intro p q h
    simp only [Finset.mem_singleton] at h
    have e : ¬ (p = site ∧ q = site) := by tauto
    simp [impulse,onlyAtJ,e]
  · intro p q
    unfold impulse onlyAtJ
    split
    · rename_i e
      obtain ⟨a,b⟩ := e
      subst p; subst q
      norm_num [jointLaw,rowLaw,tag,ph,shifted,phaseAt,site,origin,toC,map_ofNat]
    · exact lawZero _

theorem afterService {g : Ctx} (w : Word Fr gTwo g) {y : St g}
    (e : Executes step w served y) : native y.1.2 := follow w e original
end

end Seeker.Return215
