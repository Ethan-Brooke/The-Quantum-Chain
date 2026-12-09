import SourceTurn
import ServingMotion

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside (twoModulators)

namespace APFOne.TurnWriter

abbrev knock : Fr gTwo gTwo := .knockBoth (0,0)
def writer (p : V3) : Fr gTwo gTwo := .grid _ (.mkPair (0,0) p false)
def orbit : Nat → St gTwo → St gTwo
  | 0, x => x
  | n+1, x => orbit n (act knock x)

def afterKnocks {h : Ctx} : Nat → Word Fr gTwo h → Word Fr gTwo h
  | 0, w => w
  | n+1, w => .cons knock (afterKnocks n w)

theorem execution_after_knocks {h : Ctx} (n : Nat) (w : Word Fr gTwo h) (x : St gTwo) (y : St h) :
    Executes step (afterKnocks n w) x y ↔ Executes step w (orbit n x) y := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    constructor
    · rintro ⟨_, ⟨_,rfl⟩, tail⟩
      exact (ih (act knock x)).mp tail
    · intro tail
      exact ⟨_,⟨trivial,rfl⟩,(ih (act knock x)).mpr tail⟩

theorem guard_at_every_phase (n : Nat) (p : V3) (x : St gTwo) :
    runs (writer p) (orbit n x) ↔ runs (writer p) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    exact (ih (act knock x)).trans ((what_the_grid_can_gain_is_the_same_after_the_turn).2 p false x.1.2)

theorem writer_commutes (p : V3) (x : St gTwo) :
    act (writer p) (act knock x) = act knock (act (writer p) x) := by
  exact Prod.ext (Prod.ext rfl ((the_turn_commutes_with_every_making_of_the_grid).2 p false x.1.2).symm) rfl

theorem commutes_at_every_phase (n : Nat) (p : V3) (x : St gTwo) :
    act (writer p) (orbit n x) = orbit n (act (writer p) x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    exact (ih (act knock x)).trans (congrArg (orbit n) (writer_commutes p x))

theorem writer_after_knocks_iff (n : Nat) (p : V3) (x y : St gTwo) :
    Executes step (afterKnocks n (Word.single (writer p))) x y ↔
      runs (writer p) x ∧ y = orbit n (act (writer p) x) := by
  rw [execution_after_knocks]
  constructor
  · rintro ⟨_,⟨hg,rfl⟩,he⟩
    exact ⟨(guard_at_every_phase n p x).mp hg,he.symm.trans (commutes_at_every_phase n p x)⟩
  · rintro ⟨hg,rfl⟩
    exact ⟨_,⟨(guard_at_every_phase n p x).mpr hg,rfl⟩,commutes_at_every_phase n p x⟩

def writeServe (p : V3) : Word Fr gTwo gTwo := .cons (writer p) (pKeepTwo p).val.2

theorem bill_at_every_phase (n : Nat) (p : V3) :
    resource gTwo ⟨gTwo, afterKnocks n (writeServe p)⟩ = resource gTwo (pKeepTwo p).val := by
  induction n with
  | zero =>
    change ({APFPaper6.TiedGrid.pairRec (0,0) p false} : Finset _).map (inlE gTwo) ∪
      resource gTwo (pKeepTwo p).val = _
    rw [ServingMotion.original_records]
    exact Finset.union_eq_right.mpr Finset.subset_union_left
  | succ n ih =>
    change keptFrag gTwo gTwo gTwo knock ∪ resource gTwo ⟨gTwo,afterKnocks n (writeServe p)⟩ = _
    rw [ih,ServingMotion.original_records]
    apply Finset.union_eq_right.mpr
    intro r hr
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hr
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨k,Finset.mem_univ _,rfl⟩)

theorem write_serve_iff (C : NNReal) (hC : 1 ≤ C) (n : Nat) (p : V3) (x : St gTwo) :
    InClass C gTwo x ⟨gTwo,afterKnocks n (writeServe p)⟩ ↔ runs (writer p) x := by
  constructor
  · rintro ⟨⟨y,he⟩,_⟩
    obtain ⟨_,⟨hg,_⟩,_⟩ := (execution_after_knocks n _ x y).mp he
    exact (guard_at_every_phase n p x).mp hg
  · intro hg
    let z := act (writer p) (orbit n x)
    have record : z.1.1 (APFPaper6.TiedGrid.pairRec (0,0) p false) = true :=
      Function.update_self ..
    refine ⟨⟨ServingMotion.finish z,(execution_after_knocks n _ x _).mpr
      ⟨z,⟨(guard_at_every_phase n p x).mpr hg,rfl⟩,(ServingMotion.executes_iff _ _ _).mpr ⟨record,rfl⟩⟩⟩,?_⟩
    rw [bill_at_every_phase]
    exact (ServingMotion.admitted_from_start C hC p Finset.univ).2

#print axioms writer_after_knocks_iff
#print axioms write_serve_iff
#print axioms bill_at_every_phase
end APFOne.TurnWriter
