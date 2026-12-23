/-
name: APFVoid_On_096_laps_of_one_way_act_on_a_single_start_as_one_linear_rule_of_its_two_components_got_cell_by_cell_from_the_cells_just_behind_and_just_ahead
title: On 096 laps of one way act on a single start as one linear rule of its two components, got cell by cell from the cells just behind and just ahead
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 036, two local sign controls on one 096 flight (Closet void/member-local-units-096), 23 December 2026, 13:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. tick, off: one step of the rule, and nothing past the edge.
 2. computed, laps, second, first, onDelta, firstOnSlice: laps of either way are the rule.
note: The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheRuleOfAFlightOnOneWay
import Theorems.Thm_APFVoid_On_096_all_nine_preparations_reach_one_inlet_where_the_whole_field_is_that_of_none_plus_a_measured_part_for_each_bank_and_the_merge_gives_their_total_at_five_units
import Definitions.Def_APFVoid_TheWholeWordOfEachOfTheNinePreparationsAndTheFieldAtTheInlet

set_option autoImplicit false

namespace Astra.LocalKernel096

open APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWays (Joint2)

open TwoWaysGrid (JField zeroJ onlyAtJ swapJ)

open TicksBeforePair (site)

theorem tick (t : Nat) (p : V3) {l r : Joint2}
    (left : basis t (MarkGrid.behind (axis t) p)=l) (right : basis t (MarkGrid.ahead (axis t) p)=r) :
    basis (t+1) p = mergeRows l r := by rw [basis,left,right]

private theorem past (j : Fin 3) (e p : V3) (h : outside (MarkGrid.ahead j e) p) :
    outside e (MarkGrid.behind j p) ∧ outside e (MarkGrid.ahead j p) := by
  fin_cases j <;> simp [outside,MarkGrid.behind,MarkGrid.ahead] at * <;> omega

theorem off (t : Nat) (p : V3) (h : outside (extent t) p) : basis t p=zeroJ := by
  induction t generalizing p with
  | zero =>
    have neq : p≠site := by intro eq; subst p; exact (by decide : ¬outside (extent 0) site) h
    simp [basis,neq]
  | succ n ih =>
    obtain ⟨l,r⟩ := past _ _ _ h
    rw [basis,ih _ l,ih _ r]; rfl

theorem computed (n : Nat) (v : Num4) (p : V3) :
    evolve n (single v) p = applyRow (basis n p) v := by
  induction n generalizing p with
  | zero =>
    by_cases eq : p=site <;> apply Num4.ext <;>
      simp [evolve,single,basis,eq,applyRow,TwoWays.cmul,nadd,zero,zeroJ]
  | succ n ih =>
    change mergeRow (evolve n (single v) _) (evolve n (single v) _) = _
    rw [ih,ih,basis]
    apply Num4.ext <;> simp [applyRow,mergeRows,mergeRow,nadd,TwoWays.cmul] <;> ring

theorem laps (n : Nat) (F : V3 → Num4) : flyRow^[n] F = evolve (3*n) F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Nat.mul_succ]
    have ax (d : Nat) : axis (3*n+d)=axis d := by
      unfold axis; congr 1; omega
    simp only [flyRow,evolve,show axis (3*n+2) = 0 from ax 2,
      show axis (3*n+1) = 2 from ax 1,show axis (3*n) = 1 from ((ax 0).trans (by rfl))]

theorem second (n : Nat) (F : JField) (p q : V3) :
    (RouteRim096.secondLap^[n] F) p q =
    ((evolve (3*n) (row1 F p true)) q,(evolve (3*n) (row1 F p false)) q) := by
  have each (i : Bool) : row1 (RouteRim096.secondLap^[n] F) p i = flyRow^[n] (row1 F p i) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',←ih]; cases i <;> rfl
  rw [←laps,←laps,←each true,←each false]; rfl

theorem first (n : Nat) (F : JField) (p q : V3) :
    (RouteRim096.firstLap^[n] F) p q = swapJ
    ((evolve (3*n) (row2 F q true)) p,(evolve (3*n) (row2 F q false)) p) := by
  have each (i : Bool) : row2 (RouteRim096.firstLap^[n] F) q i = flyRow^[n] (row2 F q i) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',←ih]; cases i <;> rfl
  rw [←laps,←laps,←each true,←each false]; rfl

theorem onDelta (n : Nat) (x : Joint2) (q : V3) :
    (RouteRim096.secondLap^[n] (onlyAtJ site site x)) site q=applyRows (basis (3*n) q) x := by
  have left (i : Bool) : row1 (onlyAtJ site site x) site i = single (if i then x.1 else x.2) := by
    funext p; by_cases e : p=site <;> cases i <;> simp [row1,onlyAtJ,single,e,zero,zeroJ]
  rw [second,left,left,computed,computed]; rfl

theorem firstOnSlice (n : Nat) (F : JField) (q : V3) (x : Joint2)
    (slice : ∀ p,F p q=if p=site then x else zeroJ) (p : V3) :
    (RouteRim096.firstLap^[n] F) p q = firstRows (basis (3*n) p) x := by
  have h (i : Bool) : row2 F q i=single (if i then (swapJ x).1 else (swapJ x).2) := by
    funext z; by_cases e : z=site <;> cases i <;> simp [row2,slice,single,e,zeroJ,zero,swapJ]
  rw [first,h,h,computed,computed]; rfl

end Astra.LocalKernel096
