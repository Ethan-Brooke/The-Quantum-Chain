/-
name: APFVoid_a_heading_made_at_home_never_comes_back_with_the_opposite_heading_there_so_it_is_not_the_home_reference
title: A heading made at home never comes back with the opposite heading there, so it is not the home reference
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. A field that is one selected heading of one way at home, flown on, keeps that form under ticks, turns and rereads.
 2. Back at clock zero it has no amplitude on the opposite heading at home, after any number of flights.
 3. So it is never the original home joint, which has both; and a pair write there keeps the form.
note: The 093 trial as supplied: its fields, its joint grammar and its original service. A calibrated instrument, and no input is replaced. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_OneSelectedHeadingOfOneWayFlownFromHome
import Theorems.Thm_APFVoid_with_the_reference_fixed_the_three_original_keys_leave_the_second_port_empty_and_the_writer_closed_and_a_second_packet_costs_at_least_four
import Definitions.Def_APFVoid_TheHomeReferenceKeptInEitherOfTwoSenses

set_option autoImplicit false

namespace Astra.FourBranch093

open APFPaper6 APFPaper6.TurnRule3 APFOne

open APFPaper6.MarkGrid (onlyAt tickField)

open APFPaper6.TwoWaysGrid (JField pairF gainPair madeF madeFirstF madeSecondF madePairF onlyAtJ zeroJ)

open APFOne.TicksBeforePair (site)

open Seeker.Pre128 (staged nextStage homeSlice)

open Seeker.FlightSymbol (Slice)

open Astra.FixedReference093 (home)

theorem reset (b s : Bool) (c : TiedGrid.Ctx) (F : JField) (clock : TwoWays.axisOf b c = 0) :
    branch b s c (madeF b site s F) := by
  let other : Slice := if b then fun q => if s then (F site q).1 else (F site q).2
    else fun p => if s then (TwoWaysGrid.swapJ (F p site)).1 else (TwoWaysGrid.swapJ (F p site)).2
  refine ⟨0,other,?_⟩
  rw [clock]
  funext p q
  cases b <;> cases s <;> by_cases hp : p=site <;> by_cases hq : q=site <;>
    simp [madeF,madeFirstF,madeSecondF,TwoWays.gainFirst,TwoWays.gainSecond,MarkWorld.partOn,
      other,product,pairF,staged,basis,onlyAt,TwoWays.pairOf,TwoWays.cmul,TwoWaysGrid.swapJ,zeroJ,hp,hq]

theorem first {b s c F} (h : branch b s c F) :
    branch b s (c.1+1,c.2) (TwoWaysGrid.tickFirst (c.1+1) F) := by
  obtain ⟨n,a,rfl⟩ := h
  cases b
  · exact ⟨n,tickField (c.1+1) a,TwoWaysGrid.the_rule_for_the_first_way_carries_a_pair_as_a_pair ..⟩
  · obtain ⟨m,e⟩ := nextStage c.1 n (basis s)
    exact ⟨m,a,(TwoWaysGrid.the_rule_for_the_first_way_carries_a_pair_as_a_pair ..).trans
      (congrArg (fun u => pairF u a) e)⟩

theorem second {b s c F} (h : branch b s c F) :
    branch b s (c.1,c.2+1) (TwoWaysGrid.tickSecond (c.2+1) F) := by
  obtain ⟨n,a,rfl⟩ := h
  cases b
  · obtain ⟨m,e⟩ := nextStage c.2 n (basis s)
    exact ⟨m,a,(TwoWaysGrid.the_rule_for_the_second_way_carries_a_pair_as_a_pair ..).trans
      (congrArg (pairF a) e)⟩
  · exact ⟨n,tickField (c.2+1) a,TwoWaysGrid.the_rule_for_the_second_way_carries_a_pair_as_a_pair ..⟩

theorem turn {b s c F} (h : branch b s c F) : branch b s c (turnField F) := by
  obtain ⟨n,a,rfl⟩ := h
  refine ⟨n,fun p => turnInPlace uTurn (a p),?_⟩
  funext p q
  cases b <;> apply Prod.ext <;> apply Num4.ext <;>
    simp [turnField,turnJ,turn_eq,product,pairF,TwoWays.pairOf,TwoWays.cmul] <;> ring

/-- At the aligned home slice, the occupied single way has its original heading. -/
theorem homeMask {b s F} (h : branch b s (0,0) F) :
    (if b then TwoWays.gainFirst s (F site site) else TwoWays.gainSecond s (F site site)) = F site site := by
  obtain ⟨n,a,rfl⟩ := h
  have e : staged 0 n (basis s) site = CornerScalar.num (Seeker.FlightSymbol.gain n) (basis s) :=
    homeSlice (basis s) n
  cases b <;> simp only [product,Bool.false_eq_true,reduceIte,TwoWays.axisOf,pairF] <;>
    rw [e] <;> cases s <;>
    simp [basis,CornerScalar.num,TwoWays.gainFirst,TwoWays.gainSecond,TwoWays.pairOf,TwoWays.cmul,MarkWorld.partOn]

theorem excludes {b s F} (h : branch b s (0,0) F) : F site site ≠ home := by
  intro eq
  have mask := homeMask h
  rw [eq] at mask
  cases b <;> cases s <;> revert mask <;> decide +kernel

private theorem maskPair (b s : Bool) (j : TwoWays.Joint2)
    (mask : (if b then TwoWays.gainFirst s j else TwoWays.gainSecond s j) = j) :
    (if b then TwoWays.gainFirst s (gainPair false j) else TwoWays.gainSecond s (gainPair false j)) =
      gainPair false j := by
  conv_rhs => rw [← mask]
  cases b <;> cases s <;> rfl

theorem pair {b s F} (h : branch b s (0,0) F) : branch b s (0,0) (madePairF site false F) := by
  let G := madePairF site false F
  have same : madeF b site s G = G := by
    have on := maskPair b s _ (homeMask h)
    funext p q
    cases b <;> cases s <;> by_cases hp : p=site <;> by_cases hq : q=site <;>
      simp_all [G,madeF,madeFirstF,madeSecondF,madePairF,onlyAtJ,zeroJ,TwoWays.gainFirst,
        TwoWays.gainSecond,MarkWorld.partOn,gainPair,Prod.ext_iff,Num4.ext_iff] <;> omega
  rw [← show madeF b site s G = madePairF site false F from same]
  exact reset b s _ _ (by cases b <;> rfl)

end Astra.FourBranch093
