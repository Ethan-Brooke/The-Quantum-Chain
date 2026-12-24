/-
name: APFSeeker_Both_ends_are_holds_of_the_two_rings_outputs_that_go_with_the_common_knock_and_one_order_tried_on_two_opposite_starts_tells_as_much_as_both_orders_on_one
title: Both ends are holds of the two rings outputs that go with the common knock, and one order tried on two opposite starts tells as much as both orders on one
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 363 (Closet seeker/363), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. compatible, inverse, represented, table: the two turns as holds, and any table kept by the single knock is kept by both.
 2. common_half, half_law: what a hold that goes with the common knock does at half a turn.
 3. reflect_list, reflect_case, one_order: the mirror of an order and the opposite start.
note: A Seeker side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheOutputsOfAFixedRingAndAMovingOneAndTheTwoTurnsAsHolds
import Theorems.Thm_APFSeeker_Two_orders_of_the_same_thirteen_events_with_crossings_in_the_same_places_and_the_same_gates_tried_bring_a_ring_one_quarter_turn_on_and_one_quarter_turn_back
import Definitions.Def_APFSeeker_TwoOrdersOfThirteenEventsOnARingAndWhatIsCountedAlongThem

set_option autoImplicit false

namespace Order363

open LawsOfForm CausalOrder OwnMotion

open APFPaper5.K1.SideAndRing (St held knock)

open APFSib.MobiusOccupant.ContextHoldReach (Outs cknock rearr)

theorem compatible (b : Bool) : Compatible (rotate b) := by
  intro o
  funext p
  obtain ⟨i,j⟩ := p
  fin_cases i <;> cases j <;> cases b <;>
    simp [rotate,rearr,exchange,cknock]

theorem inverse (b : Bool) (o : Outs 2) : rotate (!b) (rotate b o) = o := by
  funext p
  obtain ⟨i,j⟩ := p
  fin_cases i <;> cases j <;> cases b <;>
    simp [rotate,rearr,exchange]

theorem represented (r u : St) (h : held u) (b : Bool) :
    output r (advance b u) = rotate b (output r u) := by
  funext p
  obtain ⟨i,j⟩ := p
  fin_cases i
  · cases j <;> cases b <;> simp [rotate,rearr,exchange,output]
  · rcases OwnMotion.four u h with rfl|rfl|rfl|rfl <;> cases j <;> cases b <;> rfl

open APFBuilder.K1OnHeldRings (sg KeepsSigned knockPerm knockSign)

/-- Any K1 table kept by the individual knock is kept by both orderings.
    Even this comparison only requires the individual knock clause. -/
theorem table (G : Fin 2 × Bool → Fin 2 × Bool → ℝ)
    (h : KeepsSigned G (knockPerm 1) (knockSign 1)) (b : Bool) :
    KeepsSigned G exchange (fun p => if p.1 = 0 then false else p.2 == b) := by
  have e (i : Fin 2 × Bool) : knockPerm 1 i = exchange i := by
    obtain ⟨j,k⟩ := i
    fin_cases j <;> cases k <;> rfl
  have f (i : Fin 2 × Bool) : exchange (exchange i) = i := exchange.left_inv i
  intro i j
  cases b
  · have a (p : Fin 2 × Bool) : (if p.1 = 0 then false else p.2 == false) = knockSign 1 p := by
      obtain ⟨m,n⟩ := p
      fin_cases m <;> cases n <;> rfl
    simp only [a]
    rw [← e,← e]
    exact h i j
  · have a (p : Fin 2 × Bool) : (if p.1 = 0 then false else p.2 == true) =
        knockSign 1 (exchange p) := by
      obtain ⟨m,n⟩ := p
      fin_cases m <;> cases n <;> rfl
    have k := h (exchange i) (exchange j)
    rw [e,e,f,f] at k
    simp only [a]
    rw [← k]
    cases knockSign 1 (exchange i) <;> cases knockSign 1 (exchange j) <;> simp [sg]

theorem common_half (o : Outs 2) (p : Fin 2 × Bool) :
    cknock (cknock o) p = !o p := by
  obtain ⟨i,j⟩ := p
  cases j <;> simp [cknock]

theorem half_law {f : Outs 2 → Outs 2} (hf : Compatible f) (o : Outs 2)
    (p : Fin 2 × Bool) : f (cknock (cknock o)) p = !f o p := by
  rw [hf,hf,common_half]

/-- Reflection of the schedule is conjugation by the E4 permutation. -/
theorem reflect_list (d : Bool) (g : Gates) (l : List Blank362.Selection) :
    Blank362.finish d (swapG g) (l.map swapG) = swapG (Blank362.finish d g l) := by
  have one (u q : Gates) :
      Blank362.refresh d (swapG u) (swapG q) = swapG (Blank362.refresh d u q) := by
    funext j
    rw [CausalOrder.permutes]
    unfold Blank362.refresh
    rw [gate_symmetry,CausalOrder.permutes,CausalOrder.permutes,CausalOrder.permutes]
  induction l generalizing g with
  | nil => rfl
  | cons q l ih =>
    change Blank362.finish d (Blank362.refresh d (swapG g) (swapG q)) (l.map swapG) =
      swapG (Blank362.finish d (Blank362.refresh d g q) l)
    rw [one,ih]

theorem reflect_case (y : St) :
    Blank362.checkEnd false (twin y) = twin (Blank362.checkEnd true y) := by
  refine Prod.ext rfl ?_
  have k := reflect_list y.1 (swapG y.2) Blank362.first
  rw [CausalOrder.twice] at k
  exact (CausalOrder.twice _).symm.trans (congrArg swapG k.symm)

/-- One order on opposite inputs is enough. Neither reversibility nor
    implementation of the *other* order as a hold is used. -/
theorem one_order (y : St) (a : held (Blank362.checkEnd true y)) :
    Blank362.read3 false y = Blank362.read3 true y ↔
    Blank362.read3 false (twin y) ≠ Blank362.read3 false y := by
  have h := (PhaseRetention.opposite _ a).2.2
  unfold Blank362.read3
  rw [reflect_case]
  exact (by decide : ∀ a b c : Bool, c ≠ b → (a = b ↔ c ≠ a)) _ _ _ h

end Order363
