import RelativeOrbit
import RingBasin

set_option autoImplicit false
set_option maxRecDepth 8000
open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm

namespace APFOne.RelativeRead

private abbrev R := APFPaper5.K1.SideAndRing.knock
private abbrev held := APFPaper5.K1.SideAndRing.held
private abbrev LS := APFPaper5.K1.SideAndRing.St
private def gates (z : LS) : Outputs := (z.2 3,z.2 7)

private theorem read_right (s : St gTwo) (n : Nat) :
    readsCell (secondOf (moved s 0 n).2) = R^[n] (readsCell (secondOf s.2)) := by
  have k := (APFMark.Wired.the_two_parts_after_knocks_of_both_places 0 n s.2).2
  change readsCell (secondOf (knockFirst^[0] (knockSecond^[n] s.2))) = _
  rw [k,knocks_given_the_cell_read_as_the_archives_knocks]

private theorem compare_at (s : St gTwo) (n : Nat) :
    code (moved s 0 n) = compareBits (outs (firstOf s.2)) (gates (R^[n] (readsCell (secondOf s.2)))) := by
  have l := (APFMark.Wired.the_two_parts_after_knocks_of_both_places 0 n s.2).1
  change firstOf (moved s 0 n).2 = firstOf s.2 at l
  change compareBits (outs (firstOf (moved s 0 n).2)) (gates (readsCell (secondOf (moved s 0 n).2))) = _
  rw [l,read_right]

private theorem held_twice (s : St gTwo) (h : held (readsCell (secondOf (moved s 0 2).2))) :
    code (moved s 0 4) = quarter (quarter (code (moved s 0 2))) := by
  let z := secondOf (moved s 0 2).2
  let K := knockIn cellIn
  have u := with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs z h
  have v := with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs (K z) u.1
  have one : outs (K z) = quarter (outs z) := Prod.ext u.2.1 u.2.2
  have again : outs (K (K z)) = quarter (outs (K z)) := Prod.ext v.2.1 v.2.2
  have q : outs (K (K z)) = quarter (quarter (outs z)) :=
    again.trans (congrArg quarter one)
  have h4 : gates (R^[4] (readsCell (secondOf s.2))) = outs (K (K z)) := by
    change _ = gates (readsCell (knockIn cellIn (knockIn cellIn z)))
    rw [a_knock_given_the_cell_reads_as_the_archives_knock,a_knock_given_the_cell_reads_as_the_archives_knock]
    dsimp only [z]
    rw [read_right]
    rfl
  have h2 : gates (R^[2] (readsCell (secondOf s.2))) = outs z :=
    congrArg gates (read_right s 2).symm
  rw [compare_at,compare_at,h4,h2,q]
  exact (by decide : ∀ a b : Outputs, compareBits a (quarter (quarter b)) = quarter (quarter (compareBits a b))) _ _

/-- Each individual original bit detects the four-cycle basin after its two-knock
transient. The first ring can be any state; no initial settling or paid grid is
needed for the state identity. On a paid input the earlier experiments read it. -/
theorem detects_basin (s : St gTwo) :
    ((code (moved s 0 4)).1 ≠ (code (moved s 0 2)).1 ↔ held (readsCell (secondOf (moved s 0 2).2))) ∧
    ((code (moved s 0 4)).2 ≠ (code (moved s 0 2)).2 ↔ held (readsCell (secondOf (moved s 0 2).2))) := by
  classical
  by_cases h : held (readsCell (secondOf (moved s 0 2).2))
  · rw [held_twice s h]
    have b := (by decide : ∀ x : Outputs, (quarter (quarter x)).1 ≠ x.1 ∧ (quarter (quarter x)).2 ≠ x.2) (code (moved s 0 2))
    exact ⟨iff_of_true b.1 h,iff_of_true b.2 h⟩
  · have b := (RingBasin.after_two (readsCell (secondOf s.2))).2.1
    have h' := h
    rw [read_right] at h'
    have e : R^[4] (readsCell (secondOf s.2)) = R^[2] (readsCell (secondOf s.2)) := by
      by_contra ne
      exact h' (b.mp ne)
    have eq : code (moved s 0 4) = code (moved s 0 2) := by rw [compare_at,compare_at,e]
    rw [eq]
    exact ⟨iff_of_false (by simp) h,iff_of_false (by simp) h⟩

/-- Original preparations specified only by the drive and eight bits on the
second ring. They leave the grid, own cells and complete first ring alone. -/
def setSecond (s : St gTwo) (drive : Bool) (word : BitVec 8) : St gTwo :=
  (s.1,(s.2.1,fun i => if i.val < 9 then s.2.2 i else
    let bit := if i.val = 9 then drive else word.getLsbD (i.val-10)
    if bit then marked else Form.blank))

private theorem set_model (s : St gTwo) (d : Bool) (w : BitVec 8) :
    readsCell (secondOf (setSecond s d w).2) = RingBasin.decode (d,w) := by
  refine Prod.ext ?_ (funext ?_)
  · cases d <;> rfl
  · intro i
    have val (b : Bool) : value (if b then marked else Form.blank) = b := by cases b <;> rfl
    fin_cases i <;> exact val _

/-- The canonical blank short control has a different drive after one knock,
but all relative readings agree at zero, one, and two. -/
theorem blank_control (s : St gTwo) :
    let x := setSecond s false 0
    code (moved x 0 0) = code (moved x 0 1) ∧ code (moved x 0 1) = code (moved x 0 2) ∧
    (readsCell (secondOf (moved x 0 0).2)).1 ≠ (readsCell (secondOf (moved x 0 1).2)).1 := by
  dsimp only
  simp only [compare_at,read_right,set_model]
  exact ⟨rfl,rfl,by decide⟩

/-- A different raw preparation with a short eventual cycle gives a genuine
one-step transient. Over any first ring, the two-bit joint output detects it. -/
theorem transient_control (s : St gTwo) :
    let x := setSecond s true 216
    code (moved x 0 0) ≠ code (moved x 0 1) ∧
    code (moved x 0 0) = code (moved x 0 2) ∧
    ¬ held (readsCell (secondOf (moved x 0 2).2)) := by
  dsimp only
  simp only [compare_at,read_right,set_model]
  refine ⟨?_,rfl,?_⟩
  · change compareBits _ (true,true) ≠ compareBits _ (false,true)
    exact (by decide : ∀ a : Outputs, compareBits a (true,true) ≠ compareBits a (false,true)) _
  · intro eq
    have h := congrFun eq (1 : Fin 8)
    exact Bool.noConfusion (show false = true from h)

#print axioms detects_basin
#print axioms blank_control
#print axioms transient_control
end APFOne.RelativeRead
