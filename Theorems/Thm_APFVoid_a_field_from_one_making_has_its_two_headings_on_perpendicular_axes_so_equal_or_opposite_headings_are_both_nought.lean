/-
name: APFVoid_a_field_from_one_making_has_its_two_headings_on_perpendicular_axes_so_equal_or_opposite_headings_are_both_nought
title: A field from one making has its two headings on perpendicular axes, so equal or opposite headings are both nought
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. A one-way field made at one place on one heading, by any complex amount, keeps its two headings on perpendicular axes, up
    to that amount, under every tick and turn.
 2. So where its two headings are equal, or opposite, both are nought.
note: The 093 trial as supplied: its fields, its joint grammar and its original service. A calibrated instrument, and no input is replaced. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_AOneWayFieldThatIsAComplexAmountTimesOneWithPerpendicularHeadings
import Theorems.Thm_APFVoid_with_the_reference_fixed_no_preparation_of_four_keys_with_the_service_puts_anything_at_the_second_port
import Definitions.Def_APFVoid_APreparationWithTheOriginalServiceAfterIt

set_option autoImplicit false

namespace Astra.FiveHeading093

open APFPaper6 APFPaper6.TurnRule3 APFOne

open APFPaper6.MarkGrid (onlyAt tickField)

open APFPaper6.TwoWaysGrid (pairF zeroJ onlyAtJ)

open APFOne.TicksBeforePair (site)

open APFOne.CornerScalar (num)

open Seeker.FlightSymbol (Slice)

open Seeker.Phase126 (Valid band height axis)

open Astra.FourBranch093 (basis)

theorem initial (p : V3) (s : Bool) (c : ℤ × ℤ) : ray (impulse p s c) := by
  let t := height site + height p + (if s then 0 else 2)
  refine ⟨c,onlyAt p (basis s),t,rfl,?_⟩
  have e : embed (onlyAt p (basis s)) = onlyAtJ site p (basis s,⟨0,0,0,0⟩) := by
    funext x y
    by_cases hx : x=site <;> by_cases hy : y=p <;>
      simp [embed,onlyAt,onlyAtJ,hx,hy,zeroJ]
  rw [e]; apply Seeker.Phase126.single
  have off : t-height site-height p = (if s then 0 else 2) := by dsimp [t]; ring
  rw [off]; cases s <;> norm_num [band,axis,basis]

theorem tick (k : Fin 3) {u : Slice} (h : ray u) : ray (tickField k u) := by
  obtain ⟨c,v,t,rfl,ok⟩ := h
  refine ⟨c,tickField k v,t+1,?_,?_⟩
  · funext p; apply Num4.ext <;> simp [num,tickField,TwoWays.cmul,MarkWorld.relay] <;> ring
  · have e : TwoWaysGrid.tickSecond k (embed v) = embed (tickField k v) := by
      funext p q; by_cases hp : p=site <;>
        simp [TwoWaysGrid.tickSecond,embed,tickField,MarkWorld.relay,hp,zeroJ]
    exact e ▸ Seeker.Phase126.second t _ ok k

theorem turn {u : Slice} (h : ray u) : ray (spun u) := by
  obtain ⟨⟨a,b⟩,v,t,rfl,ok⟩ := h
  refine ⟨(-b,a),v,t,?_,ok⟩
  funext p; apply Num4.ext <;> simp [spun,num,turn_eq,TwoWays.cmul] <;> ring

theorem topScale (a b : ℤ) (x : Num4) : top (TwoWays.cmul a b x) = (⟨a,b⟩ : ℂ) * top x := by
  apply Complex.ext <;> simp [top,TwoWays.cmul,Complex.mul_re,Complex.mul_im]

theorem botScale (a b : ℤ) (x : Num4) : bot (TwoWays.cmul a b x) = (⟨a,b⟩ : ℂ) * bot x := by
  apply Complex.ext <;> simp [bot,TwoWays.cmul,Complex.mul_re,Complex.mul_im]

theorem safeAt {u : Slice} (h : ray u) (p : V3) : safe (u p) := by
  obtain ⟨⟨a,b⟩,v,t,rfl,ok⟩ := h
  have ax := ok site p
  rw [show embed v site p = (v p,⟨0,0,0,0⟩) from if_pos rfl] at ax
  have pure : safe (v p) := by
    generalize band (t-height site-height p) = d at ax
    generalize v p = q at ax ⊢
    obtain ⟨r,i,j,k⟩ := q
    cases d <;> simp [axis] at ax <;> obtain ⟨rfl,rfl⟩ := ax <;> constructor <;> intro eq <;>
      have re := congrArg Complex.re eq <;> have im := congrArg Complex.im eq <;>
      simp only [top,bot,Complex.neg_re,Complex.neg_im,Int.cast_zero] at re im <;>
      apply Complex.ext <;> simp only [top,Complex.zero_re,Complex.zero_im,Int.cast_zero] <;>
      linarith
  change safe (TwoWays.cmul a b (v p))
  unfold safe
  rw [topScale,botScale]
  by_cases z : (⟨a,b⟩ : ℂ) = 0
  · simp [z]
  constructor
  · intro eq; rw [pure.1 (mul_left_cancel₀ z eq),mul_zero]
  · intro eq; rw [← mul_neg] at eq
    rw [pure.2 (mul_left_cancel₀ z eq),mul_zero]

end Astra.FiveHeading093
