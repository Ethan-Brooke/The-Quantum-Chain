import FullTaskReadout

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 LawsOfForm APFMark.Inside

namespace APFOne.KeeperInterior

/-- The mark context and its entire array of off-list forms agree;
the source and destination grid contexts may differ. -/
def SameInside {g h : Ctx} (x : St g) (z : St h) : Prop :=
  ∃ e : h.2 = g.2, (cast (congrArg APFMark.Words.St e) z.2).2 = x.2.2

private theorem same_trans {a b c : Ctx} {x : St a} {y : St b} {z : St c}
    (xy : SameInside x y) (yz : SameInside y z) : SameInside x z := by
  obtain ⟨a,i⟩ := a
  obtain ⟨b,j⟩ := b
  obtain ⟨c,k⟩ := c
  obtain ⟨e,xy⟩ := xy
  obtain ⟨f,yz⟩ := yz
  change j = i at e
  change k = j at f
  subst k
  subst j
  exact ⟨rfl,yz.trans xy⟩

/-- Every fragment preserves the interior whenever it executes. -/
private def preservesEach : {g h : Ctx} → Word Fr g h → Prop
  | _, _, .nil _ => True
  | _, _, .cons f w => (∀ x y, step _ _ f x y → SameInside x y) ∧ preservesEach w

private theorem preserves_append {g h k : Ctx} (a : Word Fr g h) (b : Word Fr h k) :
    preservesEach (a.append b) ↔ preservesEach a ∧ preservesEach b := by
  induction a with
  | nil => exact ⟨fun h => ⟨trivial,h⟩,And.right⟩
  | cons f a ih =>
    change (_ ∧ preservesEach (a.append b)) ↔ (_ ∧ preservesEach a) ∧ preservesEach b
    rw [ih,and_assoc]

private theorem grid_preserves {g h : GCtx} (b : MCtx) (w : Word TiedGrid.Fr g h) :
    preservesEach (liftGrid b w) := by
  induction w with
  | nil => trivial
  | cons f w ih =>
    refine ⟨?_,ih⟩
    rintro x y ⟨_,rfl⟩
    exact ⟨rfl,rfl⟩

private theorem protocol_preserves {g : Ctx} (p : Pr g) : preservesEach p.val.2 := by
  rcases p with ⟨w,gp,_,mp,⟨a,rfl⟩,rfl⟩
  apply (preserves_append _ _).mpr
  refine ⟨grid_preserves _ _,?_,trivial⟩
  rintro x y ⟨_,rfl⟩
  exact ⟨rfl,funext (fun j => a_cell_off_the_list_drawn_is_that_cell _ _ j)⟩

private theorem run_same {g h : Ctx} (w : Word Fr g h) (x : St g) (z : St h)
    (protects : preservesEach w) (run : Executes step w x z) : SameInside x z := by
  induction w with
  | nil =>
    subst z
    exact ⟨rfl,rfl⟩
  | cons f w ih =>
    obtain ⟨y,stepRun,tailRun⟩ := run
    exact same_trans (protects.1 _ _ stepRun) (ih y z protects.2 tailRun)

/-- Every executed prefix of every original paired protocol leaves all raw
off-list forms alone, including intermediate cuts before the serving row.
There is no requirement that the ambient grid has returned. -/
theorem every_protocol_prefix_preserves_inside {g h : Ctx} (p : Pr g)
    (a : Word Fr g h) (b : Word Fr h p.val.1) (split : p.val.2 = a.append b)
    (x : St g) (y : St h) (run : Executes step a x y) : SameInside x y := by
  have quiet := protocol_preserves p
  rw [split] at quiet
  exact run_same a x y ((preserves_append _ _).mp quiet).1 run

private theorem ring_of_inside {h : Ctx} (x : St gTwo) (v : St h) (same : SameInside x v) :
    ∃ e : h.2 = twoModulators,
      readsCell (secondOf (cast (congrArg APFMark.Words.St e) v.2)) = readsCell (secondOf x.2) := by
  obtain ⟨e,eq⟩ := same
  refine ⟨e,?_⟩
  let read : (Fin 18 → Form) → APFPaper5.K1.SideAndRing.St := fun cells =>
    (value (cells 9),fun i => value (cells ⟨i.succ.val+9,Nat.add_lt_add_right i.succ.isLt 9⟩))
  exact congrArg read eq

/-- Original full-task membership supplies saturation of the two declared marks.
Every cut in that very word preserves the second drive and all eight gate values. -/
theorem full_server_ring_at_every_cut (C : NNReal) (hr : Respects C) (site : V3) (p : Pr gTwo)
    (member : p ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried) :
    (∀ {h : Ctx} (a : Word Fr gTwo h) (b : Word Fr h p.val.1), p.val.2 = a.append b →
      ∀ (x : St gTwo) (y : St h), Executes step a x y →
        ∃ e : h.2 = twoModulators,
          readsCell (secondOf (cast (congrArg APFMark.Words.St e) y.2)) = readsCell (secondOf x.2)) ∧
    (∀ (x : St gTwo) (z : St p.val.1), Executes step p.val.2 x z →
      ∀ i, marksSide p.val.1 i z = true) := by
  constructor
  · intro h a b split x y run
    exact ring_of_inside x y (every_protocol_prefix_preserves_inside p a b split x y run)
  · exact FullTaskReadout.endpoint_saturation C hr site p member

#print axioms every_protocol_prefix_preserves_inside
#print axioms full_server_ring_at_every_cut
end APFOne.KeeperInterior
