import QuarterCriterion

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm
open APFOne.ServiceMemory APFOne.TurnWriter APFOne.OccupiedFlight

namespace APFOne.RepairCapacity

abbrev Own := Fin (twoModulators.dims.1 + 1)
abbrev Cell := Own ⊕ Inside

def cell (s : St gTwo) : Cell → Bool
  | .inl i => value (s.2.1 i)
  | .inr j => value (s.2.2 j)

def address : Cell → Expr
  | .inl i => .var i.val
  | .inr j => .var (twoModulators.dims.1+1+j.val)

private theorem read_address (s : St gTwo) (i : Cell) :
    value (drawCell twoModulators.dims s.2 (address i)) = cell s i := by
  cases i with
  | inl i => exact congrArg value (a_listed_cell_drawn_is_that_cell _ _ i)
  | inr j => exact congrArg value (a_cell_off_the_list_drawn_is_that_cell _ _ j)

/-- Agreement is preserved by each fragment, including the coupled knock. -/
private theorem step_agrees {g h : Ctx} (f : Fr g h) {x y : St g} (a : ReturnTest.agrees x y) :
    ReturnTest.agrees (act f x) (act f y) := by
  obtain ⟨grid,own,inside⟩ := a
  cases f with
  | grid b f => exact ⟨congrArg (APFPaper6.TiedGrid.act f) grid,own,inside⟩
  | marks a f =>
    cases f with
    | read => exact ⟨grid,own,inside⟩
    | wire w => exact ⟨grid,APFMark.Words.a_wire_takes_states_that_agree_in_value_to_states_that_agree _ w _ _ own inside⟩
  | knockBoth =>
    have s := APFMark.Words.a_wire_takes_states_that_agree_in_value_to_states_that_agree
      twoModulators knockSecondWire _ _ own inside
    rw [(APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two x.2).2,
      (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two y.2).2] at s
    have t := APFMark.Words.a_wire_takes_states_that_agree_in_value_to_states_that_agree
      twoModulators knockFirstWire _ _ s.1 s.2
    rw [(APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two _).1,
      (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two _).1] at t
    exact ⟨congrArg (fun z : APFPaper6.TiedGrid.St => (z.1,turnField z.2)) grid,t⟩

theorem same_survivors_same_outcome {g h : Ctx} (w : Word Fr g h) {x y : St g} {u v : St h}
    (same : ReturnTest.agrees x y) (l : Executes step w x u) (r : Executes step w y v) :
    ReturnTest.agrees u v := by
  induction w with
  | nil => subst u; subst v; exact same
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,run⟩ := l
    obtain ⟨_,⟨_,rfl⟩,rest⟩ := r
    exact ih (step_agrees f same) run rest

abbrev cls (C : NNReal) (s : St gTwo) := APFB01.physicalClass (InClass C gTwo) s
abbrev target (C : NNReal) (s : St gTwo) := cls C (ServingMotion.finish s)

def wired (w : Wire twoModulators.dims) : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators w)
def wireState (w : Wire twoModulators.dims) (x : St gTwo) := act (wired w) x

theorem covered (p : V3) (w : Wire twoModulators.dims) :
    keptFrag gTwo gTwo gTwo (wired w) ⊆ resource gTwo (pKeepTwo p).val := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
  rw [ServingMotion.original_records]
  exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)

def repairWord (p : V3) (w : Wire twoModulators.dims) : Word Fr gTwo gTwo :=
  .cons (wired w) (pKeepTwo p).val.2

theorem repair_price (p : V3) (w : Wire twoModulators.dims) :
    resource gTwo ⟨gTwo,repairWord p w⟩ = resource gTwo (pKeepTwo p).val :=
  Finset.union_eq_right.mpr (covered p w)

private def chooseBit (test : Expr) (yes no : Bool) : Expr :=
  if yes then (if no then .cross .blank else test) else (if no then .cross test else .blank)

private theorem reads_choice (z : St gTwo) (e : Expr) (yes no : Bool) :
    value (drawCell _ z.2 (chooseBit e yes no)) =
      (if value (drawCell _ z.2 e) then yes else no) := by
  cases yes <;> cases no <;> cases h : value (drawCell _ z.2 e) <;>
    simp [chooseBit,drawCell,value,h]

/-- The bit selects one of two fixed patterns for the internal cells. The following full
server supplies its own two marked cells. Both branches use this very same wiring. -/
def decoder (e : Expr) (x y : St gTwo) : Wire twoModulators.dims :=
  (fun _ => .blank,fun j => chooseBit e (value (x.2.2 j)) (value (y.2.2 j)))

private theorem decoded (C : NNReal) (e : Expr) (x y z : St gTwo)
    (gridX : z.1 = x.1) (gridY : z.1 = y.1) :
    target C (wireState (decoder e x y) z) =
      (if value (drawCell _ z.2 e) then target C x else target C y) := by
  cases h : value (drawCell twoModulators.dims z.2 e)
  · apply (same_after_service_iff C (wireState (decoder e x y) z) y gridY).mpr
    intro j
    change value (drawCell twoModulators.dims z.2 (chooseBit e (value (x.2.2 j)) (value (y.2.2 j)))) = _
    simpa only [h, Bool.false_eq_true,if_false] using
      (reads_choice z e (value (x.2.2 j)) (value (y.2.2 j)))
  · apply (same_after_service_iff C (wireState (decoder e x y) z) x gridX).mpr
    intro j
    change value (drawCell twoModulators.dims z.2 (chooseBit e (value (x.2.2 j)) (value (y.2.2 j)))) = _
    simpa only [h,if_true] using (reads_choice z e (value (x.2.2 j)) (value (y.2.2 j)))

def reaches (C : NNReal) (p : V3) (w : Word Fr gTwo gTwo) (z x : St gTwo) :=
  ∃ v, Executes step (w.append (pKeepTwo p).val.2) z v ∧ cls C v = target C x

/-- A single, state-independent word before the original full service. The two branches
must recover their own former physical classes. This is stronger than keeping the family. -/
def recoverable (C : NNReal) (p : V3) (x y u v : St gTwo) :=
  ∃ w : Word Fr gTwo gTwo,
    resource gTwo ⟨gTwo,w.append (pKeepTwo p).val.2⟩ = resource gTwo (pKeepTwo p).val ∧
    reaches C p w u x ∧ reaches C p w v y

private theorem wire_reaches (C : NNReal) (p : V3) (w : Wire twoModulators.dims) (u x : St gTwo)
    (paid : u.1.1 (pairKey p) = true) (back : target C (wireState w u) = target C x) :
    reaches C p (.single (wired w)) u x := by
  exact ⟨_,⟨_,⟨trivial,rfl⟩,(ServingMotion.executes_iff p (wireState w u) _).mpr ⟨paid,rfl⟩⟩,back⟩

/-- Exact repair criterion for two specified target states and post-disturbance starts
over the same grid. The constructive direction uses one original wire before full service.
The converse ranges over *all* fixed original words, with either number of fragments. -/
theorem repair_iff (C : NNReal) (p : V3) (x y u v : St gTwo)
    (xy : x.1 = y.1) (ux : u.1 = x.1) (vy : v.1 = y.1) (paid : x.1.1 (pairKey p) = true) :
    recoverable C p x y u v ↔ target C x = target C y ∨ ∃ i, cell u i ≠ cell v i := by
  classical
  have uv := ux.trans (xy.trans vy.symm)
  have px : u.1.1 (pairKey p) = true := by rw [ux]; exact paid
  have py : v.1.1 (pairKey p) = true := by rw [vy,←xy]; exact paid
  constructor
  · rintro ⟨w,_,⟨z,runZ,eqZ⟩,⟨t,runT,eqT⟩⟩
    by_cases differs : ∃ i, cell u i ≠ cell v i
    · exact Or.inr differs
    · have h (i : Cell) : cell u i = cell v i := by_contra fun ne => differs ⟨i,ne⟩
      have a : ReturnTest.agrees u v := ⟨uv,fun i => h (.inl i),fun j => h (.inr j)⟩
      have out := same_survivors_same_outcome _ a runZ runT
      have eq : cls C z = cls C t := Quot.sound (ReturnTest.agree_gives_same_profile C _ _ out)
      exact Or.inl (eqZ.symm.trans (eq.trans eqT))
  · rintro (same | ⟨i,split⟩)
    · let w := decoder .blank x x
      have l := decoded C .blank x x u ux ux
      have r := decoded C .blank x x v (vy.trans xy.symm) (vy.trans xy.symm)
      exact ⟨.single (wired w),repair_price p w,wire_reaches C p w u x px l,
        wire_reaches C p w v y py (r.trans same)⟩
    · let e : Expr := if cell u i then address i else .cross (address i)
      have yes : value (drawCell _ u.2 e) = true := by
        cases h : cell u i <;> simp [e,h,drawCell,value,read_address]
      have no : value (drawCell _ v.2 e) = false := by
        cases h : cell u i <;> cases k : cell v i <;>
          simp_all [e,drawCell,value,read_address]
      let w := decoder e x y
      have l := decoded C e x y u ux (ux.trans xy)
      have r := decoded C e x y v (vy.trans xy.symm) vy
      rw [yes] at l
      rw [no] at r
      exact ⟨.single (wired w),repair_price p w,wire_reaches C p w u x px l,wire_reaches C p w v y py r⟩

#print axioms same_survivors_same_outcome
#print axioms repair_iff
end APFOne.RepairCapacity
