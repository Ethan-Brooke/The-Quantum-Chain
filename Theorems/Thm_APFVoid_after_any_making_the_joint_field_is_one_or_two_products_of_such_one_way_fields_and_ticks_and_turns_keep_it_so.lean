/-
name: APFVoid_after_any_making_the_joint_field_is_one_or_two_products_of_such_one_way_fields_and_ticks_and_turns_keep_it_so
title: After any making the joint field is one or two products of such one-way fields, and ticks and turns keep it so
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. A making of one way, or of the pair, leaves one product or a sum of two products of fields of the last row's class.
 2. Every tick of either way and every common turn keep that.
note: The 093 trial as supplied: its fields, its joint grammar and its original service. A calibrated instrument, and no input is replaced. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_AJointFieldThatIsOneOrTwoProductsOfOneWayFields
import Theorems.Thm_APFVoid_a_field_from_one_making_has_its_two_headings_on_perpendicular_axes_so_equal_or_opposite_headings_are_both_nought
import Definitions.Def_APFVoid_AOneWayFieldThatIsAComplexAmountTimesOneWithPerpendicularHeadings

set_option autoImplicit false

namespace Astra.FiveMasks093

open APFPaper6 APFPaper6.TurnRule3 APFOne

open APFOne.WriterBoundary (addField)

open APFPaper6.TwoWaysGrid (JField pairF madeF madeFirstF madeSecondF madePairF onlyAtJ zeroJ tickFirst tickSecond)

open APFOne.TicksBeforePair (site)

open Seeker.FlightSymbol (Slice)

open Astra.FourBranch093 (basis)

open Astra.FiveHeading093 (ray impulse spun)

theorem way (w : Bool) (p : V3) (s : Bool) (F : JField) : masked (madeF w p s F) := by
  let u := impulse p s (1,0)
  let v : Slice := if w then fun q => if s then (F p q).1 else (F p q).2
    else fun q => if s then (TwoWaysGrid.swapJ (F q p)).1 else (TwoWaysGrid.swapJ (F q p)).2
  have h := FiveHeading093.initial p s (1,0)
  left
  cases w
  · refine ⟨v,u,?_,Or.inr h⟩
    funext x y; cases s <;> by_cases hy : y=p <;>
      simp [u,v,impulse,basis,CornerScalar.num,MarkGrid.onlyAt,madeF,madeSecondF,pairF,
        TwoWays.gainSecond,MarkWorld.partOn,TwoWaysGrid.swapJ,TwoWays.pairOf,TwoWays.cmul,zeroJ,hy]
  · refine ⟨u,v,?_,Or.inl h⟩
    funext x y; cases s <;> by_cases hx : x=p <;>
      simp [u,v,impulse,basis,CornerScalar.num,MarkGrid.onlyAt,madeF,madeFirstF,pairF,
        TwoWays.gainFirst,TwoWays.pairOf,TwoWays.cmul,zeroJ,hx]

theorem pair (p : V3) (s : Bool) (F : JField) : masked (madePairF p s F) := by
  let j := F p p
  let c := if s then (j.1.r,j.1.x) else (j.1.y,j.1.z)
  let d := if s then (j.2.y,j.2.z) else (j.2.r,j.2.x)
  right
  refine ⟨impulse p true c,impulse p s (1,0),impulse p false d,impulse p (!s) (1,0),
    ?_,FiveHeading093.initial ..,FiveHeading093.initial ..,FiveHeading093.initial ..,FiveHeading093.initial ..⟩
  funext x y
  cases s <;> by_cases hx : x=p <;> by_cases hy : y=p <;>
    simp [madePairF,onlyAtJ,TwoWaysGrid.gainPair,addField,pairF,impulse,basis,CornerScalar.num,
      MarkGrid.onlyAt,c,d,j,TwoWays.pairOf,TwoWays.cmul,TwoWays.jadd,nadd,zeroJ,hx,hy]

private theorem firstAdd (k : Fin 3) (F G : JField) :
    tickFirst k (addField F G) = addField (tickFirst k F) (tickFirst k G) := by
  funext p q; apply Prod.ext <;> apply Num4.ext <;>
    simp [tickFirst,TwoWaysGrid.swapJ,MarkGrid.tickField,MarkWorld.relay,addField,TwoWays.jadd,nadd] <;> ring

private theorem secondAdd (k : Fin 3) (F G : JField) :
    tickSecond k (addField F G) = addField (tickSecond k F) (tickSecond k G) := by
  funext p q; apply Prod.ext <;> apply Num4.ext <;>
    simp [tickSecond,MarkGrid.tickField,MarkWorld.relay,addField,TwoWays.jadd,nadd] <;> ring

theorem first (k : Fin 3) {F : JField} (h : masked F) : masked (tickFirst k F) := by
  rcases h with ⟨u,v,rfl,hu⟩ | ⟨u,v,a,b,rfl,hu,hv,ha,hb⟩
  · exact Or.inl ⟨_,v,TwoWaysGrid.the_rule_for_the_first_way_carries_a_pair_as_a_pair ..,
      hu.imp (FiveHeading093.tick k) id⟩
  · rw [firstAdd,TwoWaysGrid.the_rule_for_the_first_way_carries_a_pair_as_a_pair,
      TwoWaysGrid.the_rule_for_the_first_way_carries_a_pair_as_a_pair]
    exact Or.inr ⟨_,v,_,b,rfl,FiveHeading093.tick k hu,hv,FiveHeading093.tick k ha,hb⟩

theorem second (k : Fin 3) {F : JField} (h : masked F) : masked (tickSecond k F) := by
  rcases h with ⟨u,v,rfl,hu⟩ | ⟨u,v,a,b,rfl,hu,hv,ha,hb⟩
  · exact Or.inl ⟨u,_,TwoWaysGrid.the_rule_for_the_second_way_carries_a_pair_as_a_pair ..,
      hu.imp id (FiveHeading093.tick k)⟩
  · rw [secondAdd,TwoWaysGrid.the_rule_for_the_second_way_carries_a_pair_as_a_pair,
      TwoWaysGrid.the_rule_for_the_second_way_carries_a_pair_as_a_pair]
    exact Or.inr ⟨u,_,a,_,rfl,hu,FiveHeading093.tick k hv,ha,FiveHeading093.tick k hb⟩

private theorem turnPair (u v : Slice) : turnField (pairF u v) = pairF (spun u) v := by
  funext p q; apply Prod.ext <;> apply Num4.ext <;>
    simp [turnField,spun,turnJ,turn_eq,pairF,TwoWays.pairOf,TwoWays.cmul] <;> ring

private theorem turnAdd (F G : JField) : turnField (addField F G) = addField (turnField F) (turnField G) := by
  funext p q; apply Prod.ext <;> apply Num4.ext <;>
    simp [turnField,turnJ,turn_eq,addField,TwoWays.jadd,nadd] <;> ring

theorem turn {F : JField} (h : masked F) : masked (turnField F) := by
  rcases h with ⟨u,v,rfl,hu⟩ | ⟨u,v,a,b,rfl,hu,hv,ha,hb⟩
  · exact Or.inl ⟨_,v,turnPair ..,hu.imp FiveHeading093.turn id⟩
  · rw [turnAdd,turnPair,turnPair]
    exact Or.inr ⟨_,v,_,b,rfl,FiveHeading093.turn hu,hv,FiveHeading093.turn ha,hb⟩

end Astra.FiveMasks093
