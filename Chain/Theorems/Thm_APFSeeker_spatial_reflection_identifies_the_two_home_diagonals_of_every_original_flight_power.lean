/-
APF Foundation Ledger — tree candidate, 2026-12-10
name: APFSeeker_spatial_reflection_identifies_the_two_home_diagonals_of_every_original_flight_power
title: Native spatial reflection identifies the two home gains at every flight length
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original whole-word admission, original grid fragments, Sib 325 item 3.
status: On the stated original grid domain and resource account.
statement: The grid reflection exchanges the original impulse columns, commutes with every native tick, and makes the two opposed home contributions acquire one common Gaussian gain.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheNativeReflectionAndFiniteFieldSymbolOfTheOriginalFlight
import Theorems.Thm_APFSeeker_two_flights_and_the_home_writer_return_each_successful_original_finish_up_to_its_nonzero_gain

set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld
open APFPaper6.TwoWays (cmul Joint2)
open APFPaper6.TwoWaysGrid (JField gainPair onlyAtJ zeroJ)
open APFOne.CornerScalar (num joint)
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (site)

namespace Seeker.FlightSymbol

/-- At the reversed site, an upper arrival comes from the previously outgoing lower direction. -/
theorem reflectedTick (k : Fin 3) (f : Slice) : tickField k (reflected f) = reflected (tickField k f) := by
  funext p
  have spatial : opposite (behind k p) = ahead k (opposite p) ∧
      opposite (ahead k p) = behind k (opposite p) ∧
      angle (behind k p) = angle p-1 ∧ angle (ahead k p) = angle p+1 := by
    fin_cases k <;> simp [opposite,angle,behind,ahead,V3.ext_iff] <;>
      repeat' first | constructor | ring
  obtain ⟨inv1,inv2,d1,d2⟩ := spatial
  simp only [tickField,reflected,inv1,inv2,d1,d2]
  generalize f (ahead k (opposite p)) = a
  generalize f (behind k (opposite p)) = b
  generalize angle p = t
  fin_cases t
  · change (⟨(relay (cmul 0 (-1) (exchange a))).r,(relay (cmul 0 (-1) (exchange a))).x,(relay (cmul 0 1 (exchange b))).y,(relay (cmul 0 1 (exchange b))).z⟩ : Num4) =
        cmul 1 0 (exchange ⟨(relay b).r,(relay b).x,(relay a).y,(relay a).z⟩)
    apply Num4.ext <;> simp [relay,cmul,exchange] <;> ring
  · change (⟨(relay (cmul 1 0 (exchange a))).r,(relay (cmul 1 0 (exchange a))).x,(relay (cmul (-1) 0 (exchange b))).y,(relay (cmul (-1) 0 (exchange b))).z⟩ : Num4) =
        cmul 0 1 (exchange ⟨(relay b).r,(relay b).x,(relay a).y,(relay a).z⟩)
    apply Num4.ext <;> simp [relay,cmul,exchange] <;> ring
  · change (⟨(relay (cmul 0 1 (exchange a))).r,(relay (cmul 0 1 (exchange a))).x,(relay (cmul 0 (-1) (exchange b))).y,(relay (cmul 0 (-1) (exchange b))).z⟩ : Num4) =
        cmul (-1) 0 (exchange ⟨(relay b).r,(relay b).x,(relay a).y,(relay a).z⟩)
    apply Num4.ext <;> simp [relay,cmul,exchange] <;> ring
  · change (⟨(relay (cmul (-1) 0 (exchange a))).r,(relay (cmul (-1) 0 (exchange a))).x,(relay (cmul 1 0 (exchange b))).y,(relay (cmul 1 0 (exchange b))).z⟩ : Num4) =
        cmul 0 (-1) (exchange ⟨(relay b).r,(relay b).x,(relay a).y,(relay a).z⟩)
    apply Num4.ext <;> simp [relay,cmul,exchange] <;> ring

/-- The entire unbounded sequence of native impulses has the same opposed home diagonal. -/
theorem equalDiagonal (n : ℕ) :
    (advance^[n]) (impulse true) site = exchange ((advance^[n]) (impulse false) site) := by
  have step (f : Slice) : advance (reflected f) = reflected (advance f) := by
    simp only [advance,reflectedTick]
  have power (f : Slice) : (advance^[n]) (reflected f) = reflected ((advance^[n]) f) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,step]
  have swapped : impulse true = reflected (impulse false) := by
    funext p
    have origin : opposite p = site ↔ p=site := by simp [opposite,site,V3.ext_iff]
    by_cases e : p=site
    · subst p; rfl
    · simp [reflected,impulse,onlyAt,exchange,cmul,e,origin]
  rw [swapped,power]
  apply Num4.ext <;> simp [reflected,angle,site,phase,exchange,cmul,opposite]

/-- The original two-way chart isolates each impulse. Both entries of the raw input joint
remain independent throughout; only their common scalar is identified. -/
theorem homeDiagonal (n : ℕ) (j : Joint2) :
    gainPair false (((fly^[n]) (onlyAtJ site site (gainPair false j))) site site) =
      joint (gain n) (gainPair false j) := by
  let scale (v : ℤ × ℤ) (f : Slice) : Slice := fun p => cmul v.1 v.2 (f p)
  have oneTick (k : Fin 3) (v : ℤ × ℤ) (f : Slice) :
      tickField k (scale v f) = scale v (tickField k f) := by
    funext p
    apply Num4.ext <;> simp [scale,tickField,cmul,relay] <;> ring
  have mult (v : ℤ × ℤ) (f : Slice) :
      (advance^[n]) (scale v f) = scale v ((advance^[n]) f) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,advance,oneTick]
  let row (b : Bool) (F : JField) : Slice := fun q => if b then (F site q).2 else (F site q).1
  have evolve (b : Bool) (F : JField) : row b ((fly^[n]) F) = (advance^[n]) (row b F) := by
    clear mult
    have tick (G : JField) : row b (fly G) = advance (row b G) := by cases b <;> rfl
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',tick,ih]
  let F := onlyAtJ site site (gainPair false j)
  have inputs : row false F = scale (j.1.y,j.1.z) (impulse true) ∧
      row true F = scale (j.2.r,j.2.x) (impulse false) := by
    constructor <;> funext q <;> by_cases e : q=site <;>
      simp [row,F,scale,onlyAtJ,onlyAt,impulse,cmul,gainPair,zeroJ,e]
  have low := congrFun (evolve false F) site
  have high := congrFun (evolve true F) site
  rw [inputs.1,mult] at low
  rw [inputs.2,mult] at high
  change (((fly^[n]) F) site site).1 = cmul _ _ ((advance^[n]) (impulse true) site) at low
  change (((fly^[n]) F) site site).2 = cmul _ _ ((advance^[n]) (impulse false) site) at high
  rw [equalDiagonal] at low
  change gainPair false (((fly^[n]) F) site site) = _
  simp only [gainPair,low,high]
  apply Prod.ext <;> apply Num4.ext <;> simp [gain,exchange,joint,num,cmul] <;> ring

end Seeker.FlightSymbol
