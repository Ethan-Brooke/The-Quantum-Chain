/-
APF Foundation Ledger — private research, Seeker 210
name: APFSeeker_the_even_return_exposes_a_mirror_step_taken_before_the_free_round
title: One further free round exposes the preflight exchange at the same fresh home address
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209. Original APFOne fragment semantics.
statement: One further free round exposes the preflight exchange at the same fresh home address. Scope is the original spent union on the indicated rooms and the separately priced tests.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_fresh_test_is_necessary_and_sufficient_to_break_a_three_key_comparison

set_option autoImplicit false
namespace Seeker.Profile210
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
open Seeker.Before117 (mirror reflectAt)
open Seeker.Lineage091 (move91 flightWord91)
noncomputable section

open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk

theorem twoAtHome :
    fly (fly impulse) site site = joint (0,-4) origin := by
  have h := Before117.fullColumn 2 origin site
  rw [Reuse116.smallGains.1] at h
  exact h

theorem signedReturn (c d : ℤ) :
    (move91 (move91 (signed c d served))).1.2 site site =
      (⟨0,-16*d,-16*c,0⟩,⟨16*c,0,0,16*d⟩) := by
  let switch (F : JField) : JField := fun p q => (F p q).swap
  have s : extra d impulse = field (0,-d) (switch impulse) := by
    funext p q
    by_cases e : p = site ∧ q = site
    · obtain ⟨rfl,rfl⟩ := e
      ext <;> norm_num [extra,cross,coef,Coupling.height,site,switch,impulse,onlyAtJ,origin,field,joint,num,cmul]
    simp [extra,cross,switch,impulse,onlyAtJ,e,field,joint,num,cmul,zeroJ]
  have f (F G : JField) : fly (together F G) = together (fly F) (fly G) := by
    simp only [fly,plus2]
  have scale (v : ℤ × ℤ) (F : JField) : fly (field v F) = field v (fly F) := by
    simp only [fly,(CornerScalar.tick _ _ _).2]
  have exch (F : JField) : fly (switch F) = switch (fly F) := rfl
  change fly (fly (together (field (c,0) served.1.2) (extra d served.1.2))) site site = _
  rw [ground,s,f,f,scale,scale,scale,scale,exch,exch]
  ext <;> simp [together,field,switch,twoAtHome,joint,num,nadd,cmul,origin] <;> ring

theorem returnTest (c d : ℤ) (hd : d ≠ 0) :
    separates (move91 (signed c d served)) (move91 served) (flightWord91.append (ask true)) := by
  unfold separates
  rw [flyThen,flyThen,ask,runOne,runOne]
  change gainPair true ((move91 (move91 (signed c d served))).1.2 site site) ≠ zeroJ ∧
    ¬ gainPair true (fly (fly served.1.2) site site) ≠ zeroJ
  rw [signedReturn,ground,twoAtHome]
  simp [gainPair,zeroJ,joint,num,cmul,origin,hd]
end

end Seeker.Profile210
