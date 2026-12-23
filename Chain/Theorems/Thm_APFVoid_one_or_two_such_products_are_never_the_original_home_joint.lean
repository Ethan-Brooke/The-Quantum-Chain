/-
name: APFVoid_one_or_two_such_products_are_never_the_original_home_joint
title: One or two such products are never the original home joint
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. The home joint has rank one, with equal and opposite headings. A sum of two products with perpendicular headings cannot be it.
 2. So no field of that class has the original home joint at home.
note: The 093 trial as supplied: its fields, its joint grammar and its original service. A calibrated instrument, and no input is replaced. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFVoid_after_any_making_the_joint_field_is_one_or_two_products_of_such_one_way_fields_and_ticks_and_turns_keep_it_so
import Definitions.Def_APFVoid_AJointFieldThatIsOneOrTwoProductsOfOneWayFields

set_option autoImplicit false

namespace Astra.FiveHome093

open APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField pairF)

open APFOne.WriterBoundary (addField)

open APFOne.TicksBeforePair (site)

open Astra.FixedReference093 (home)

open Astra.FiveHeading093 (safe safeAt top bot topScale botScale)

open Astra.FiveMasks093 (masked)

private theorem single {a b c d : ℂ} (h₁ : a*c=1) (h₂ : a*d=1) (h₃ : b*c= -1)
    (h : (a = -b → a=0) ∨ (c=d → c=0)) : False := by
  have live : a ≠ 0 ∧ c ≠ 0 := by
    constructor <;> intro z <;> simp [z] at h₁
  rcases h with ha | hc
  · apply live.1; apply ha; apply mul_right_cancel₀ live.2
    linear_combination h₁ + h₃
  · apply live.2; apply hc; apply mul_left_cancel₀ live.1
    linear_combination h₁ - h₂

/-- A rank-one home matrix with the 093 real headings cannot be a sum of two
    native corner products when all four one-way factors obey the axis restriction. -/
private theorem double {a b c d e f g h : ℂ}
    (h₁ : a*c+e*g=1) (h₂ : a*d+e*h=1) (h₃ : b*c+f*g= -1) (h₄ : b*d+f*h= -1)
    (sa : a = -b → a=0) (se : e = -f → e=0) (sc : c=d → c=0) (sg : g=h → g=0) : False := by
  have det : (a*f-b*e)*(c*h-d*g) = 0 := by
    linear_combination (b*d+f*h)*h₁ - (b*c+f*g)*h₂ - h₃ + h₄
  rcases mul_eq_zero.mp det with first | second
  · have az := sa (by linear_combination -b*h₁+a*h₃-g*first)
    have ez := se (by linear_combination -f*h₁+e*h₃+c*first)
    simp [az,ez] at h₁
  · have cz := sc (by linear_combination d*h₁-c*h₂+e*second)
    have gz := sg (by linear_combination h*h₁-g*h₂-a*second)
    simp [cz,gz] at h₁

private theorem topAdd (u v : Num4) : top (nadd u v) = top u + top v := by
  apply Complex.ext <;> simp [top,nadd]

private theorem botAdd (u v : Num4) : bot (nadd u v) = bot u + bot v := by
  apply Complex.ext <;> simp [bot,nadd]

theorem excludes {F : JField} (h : masked F) : F site site ≠ home := by
  intro eq
  have ht : top home.1 = 1 := by apply Complex.ext <;> norm_num [top,home,FirstPairRecord.rawJoint,TwoWays.pairOf,TwoWays.cmul]
  have hb : bot home.1 = 1 := by apply Complex.ext <;> norm_num [bot,home,FirstPairRecord.rawJoint,TwoWays.pairOf,TwoWays.cmul]
  have jt : top home.2 = -1 := by apply Complex.ext <;> norm_num [top,home,FirstPairRecord.rawJoint,TwoWays.pairOf,TwoWays.cmul]
  have jb : bot home.2 = -1 := by apply Complex.ext <;> norm_num [bot,home,FirstPairRecord.rawJoint,TwoWays.pairOf,TwoWays.cmul]
  rcases h with ⟨u,v,rfl,hu⟩ | ⟨u,v,a,b,rfl,hu,hv,ha,hb'⟩
  · have x := (congrArg (fun J : TwoWays.Joint2 => top J.1) eq).trans ht
    have y := (congrArg (fun J : TwoWays.Joint2 => bot J.1) eq).trans hb
    have z := (congrArg (fun J : TwoWays.Joint2 => top J.2) eq).trans jt
    simp only [pairF,TwoWays.pairOf,topScale,botScale] at x y z
    apply single x y z
    exact hu.imp (fun h => (safeAt h site).2) (fun h => (safeAt h site).1)
  · have x := (congrArg (fun J : TwoWays.Joint2 => top J.1) eq).trans ht
    have y := (congrArg (fun J : TwoWays.Joint2 => bot J.1) eq).trans hb
    have z := (congrArg (fun J : TwoWays.Joint2 => top J.2) eq).trans jt
    have w := (congrArg (fun J : TwoWays.Joint2 => bot J.2) eq).trans jb
    simp only [addField,TwoWays.jadd,topAdd,botAdd,pairF,TwoWays.pairOf,topScale,botScale] at x y z w
    exact double x y z w (safeAt hu site).2 (safeAt ha site).2 (safeAt hv site).1 (safeAt hb' site).1

end Astra.FiveHome093
