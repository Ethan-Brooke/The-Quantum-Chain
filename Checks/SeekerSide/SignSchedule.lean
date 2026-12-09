import SignRequirement
import Theorems.Thm_APFPaper6_two_ways_on_the_grid_each_moves_by_the_rule_and_a_pair_is_carried_as_a_pair

set_option autoImplicit false
set_option maxRecDepth 20000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside (twoModulators)
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)

namespace APFOne.SignSchedule

/-- Counts on the two ways of the actual native grid word. -/
inductive GridTicks : {c d : GCtx} → Word TiedGrid.Fr c d → Nat → Nat → Prop
  | nil (c : GCtx) : GridTicks (.nil c) 0 0
  | first {c d : GCtx} {w : Word TiedGrid.Fr (c.1+1,c.2) d} {n m : Nat} :
    GridTicks w n m → GridTicks (.cons (.tick1 c) w) (n+1) m
  | second {c d : GCtx} {w : Word TiedGrid.Fr (c.1,c.2+1) d} {n m : Nat} :
    GridTicks w n m → GridTicks (.cons (.tick2 c) w) n (m+1)

def firstN : Nat → Fin 3 → JField → JField
  | 0, _, f => f
  | n+1, k, f => firstN n (k+1) (tickFirst (k+1) f)

def secondN : Nat → Fin 3 → JField → JField
  | 0, _, f => f
  | m+1, k, f => secondN m (k+1) (tickSecond (k+1) f)

private theorem commute (n : Nat) (k j : Fin 3) (f : JField) :
    firstN n k (tickSecond j f) = tickSecond j (firstN n k f) := by
  induction n generalizing k f with
  | zero => rfl
  | succ n ih =>
    simp only [firstN,the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order,ih]

def advance : Nat → Fin 3 → Fin 3
  | 0, k => k
  | n+1, k => advance n (k+1)

theorem headings {c d : GCtx} {w : Word TiedGrid.Fr c d} {n m : Nat}
    (h : GridTicks w n m) : d.1 = advance n c.1 ∧ d.2 = advance m c.2 := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | first _ ih => exact ih
  | second _ ih => exact ih

theorem balanced {w : Word TiedGrid.Fr (0,0) (0,0)} {n m : Nat}
    (h : GridTicks w n m) (six : n + m = 6) (first : 0 < n) (second : 0 < m) :
    n = 3 ∧ m = 3 := by
  have head := (headings h).1
  change (0 : Fin 3) = advance n 0 at head
  have count : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases count with e|e|e|e|e <;> subst n
  · exact absurd head (by decide)
  · exact absurd head (by decide)
  · omega
  · exact absurd head (by decide)
  · exact absurd head (by decide)

theorem grid_execution {c d : GCtx} {w : Word TiedGrid.Fr c d} {n m : Nat}
    (h : GridTicks w n m) (book : TiedGrid.Rc → Bool) (f : JField) :
    Executes TiedGrid.step w (book,f) (book,secondN m c.2 (firstN n c.1 f)) := by
  induction h generalizing f with
  | nil => rfl
  | @first c d w n m _ ih =>
    exact ⟨_,⟨trivial,rfl⟩,ih (tickFirst (c.1+1) f)⟩
  | @second c d w n m _ ih =>
    refine ⟨(book,tickSecond (c.2+1) f),⟨trivial,rfl⟩,?_⟩
    have rest := ih (tickSecond (c.2+1) f)
    rw [commute] at rest
    exact rest

private theorem unique {g h : Ctx} (w : Word Fr g h) {x : St g} {y z : St h}
    (left : Executes step w x y) (right : Executes step w x z) : y = z := by
  induction w with
  | nil => exact left.symm.trans right
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,left⟩ := left
    obtain ⟨_,⟨_,rfl⟩,right⟩ := right
    exact ih left right

def run (w : Word TiedGrid.Fr (0,0) (0,0)) : Word Fr gTwo gTwo :=
  (liftGrid twoModulators w).append (writeServe site)

private theorem free {c d : GCtx} {w : Word TiedGrid.Fr c d} {n m : Nat}
    (h : GridTicks w n m) :
    keptByFragments (Rec := Rec) keptFrag gTwo (liftGrid twoModulators w) = ∅ := by
  induction h <;> simp [liftGrid,keptByFragments,keptFrag,TiedGrid.kf, *]

theorem bill {w : Word TiedGrid.Fr (0,0) (0,0)} {n m : Nat} (h : GridTicks w n m) :
    resource gTwo ⟨gTwo,run w⟩ = resource gTwo (pKeepTwo site).val := by
  change charge ((liftGrid twoModulators w).append (writeServe site)) = _
  rw [charge_append,show charge (liftGrid twoModulators w) = ∅ from free h,Finset.empty_union]
  exact bill_at_every_phase 0 site

/-- For these inputs, every closed six-tick route that uses both ways reaches
the same raw state before the first pair mark and gives the same complete execution. -/
theorem all_orders {w : Word TiedGrid.Fr (0,0) (0,0)} {n m : Nat}
    (h : GridTicks w n m) (six : n + m = 6) (first : 0 < n) (second : 0 < m)
    (b : Bool) (y : St gTwo) :
    Executes step (run w) (JointTicks.start b) y ↔ Executes step JointTicks.run (JointTicks.start b) y := by
  obtain ⟨rfl,rfl⟩ := balanced h six first second
  have arrival : Executes step (liftGrid twoModulators w) (JointTicks.start b) (JointTicks.arrived b) :=
    (a_grid_word_runs_in_the_one_world_exactly_as_alone twoModulators w _ _ _).mpr
      ⟨grid_execution h _ _,rfl⟩
  rw [run,JointTicks.run,executes_append,executes_append]
  constructor
  · rintro ⟨z,before,after⟩
    cases unique _ before arrival
    exact ⟨_,JointTicks.arrival b,after⟩
  · rintro ⟨z,before,after⟩
    cases unique _ before (JointTicks.arrival b)
    exact ⟨_,arrival,after⟩

theorem selects {w : Word TiedGrid.Fr (0,0) (0,0)} {n m : Nat}
    (h : GridTicks w n m) (six : n + m = 6) (first : 0 < n) (second : 0 < m)
    (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
    InClass C gTwo (JointTicks.start b) ⟨gTwo,run w⟩ ↔ b = true := by
  rw [← JointTicks.sign_selects_service C hc b]
  have same := (bill h).trans JointTicks.resource_identical.symm
  constructor
  · rintro ⟨⟨y,a⟩,cap⟩
    exact ⟨⟨y,(all_orders h six first second b y).mp a⟩,same ▸ cap⟩
  · rintro ⟨⟨y,a⟩,cap⟩
    exact ⟨⟨y,(all_orders h six first second b y).mpr a⟩,same.symm ▸ cap⟩

#print axioms balanced
#print axioms grid_execution
#print axioms bill
#print axioms all_orders
#print axioms selects

end APFOne.SignSchedule
