import EndpointTarget
import Theorems.Thm_APFPaper6_two_ways_at_a_place_as_a_world_with_records

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid

namespace APFOne.CornerScalar

def num (n : ℤ × ℤ) (a : Num4) : Num4 := TwoWays.cmul n.1 n.2 a
def joint (n : ℤ × ℤ) (J : TwoWays.Joint2) : TwoWays.Joint2 := (num n J.1,num n J.2)
def field (n : ℤ × ℤ) (F : JField) : JField := fun p q => joint n (F p q)
def state (n : ℤ × ℤ) {g : Ctx} (x : St g) : St g := ((x.1.1,field n x.1.2),x.2)

theorem tick (n : ℤ × ℤ) (k : Fin 3) (F : JField) :
    tickFirst k (field n F) = field n (tickFirst k F) ∧
    tickSecond k (field n F) = field n (tickSecond k F) := by
  constructor <;> funext p q <;> apply Prod.ext <;> apply Num4.ext <;>
    simp [field,joint,num,TwoWays.cmul,tickFirst,tickSecond,swapJ,MarkGrid.tickField,MarkWorld.relay] <;> ring

theorem turn (n : ℤ × ℤ) (F : JField) : turnField (field n F) = field n (turnField F) := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;> simp [field,joint,num,turnField,turnJ,turnInPlace,uTurn,qmul,TwoWays.cmul] <;> ring

theorem project (n : ℤ × ℤ) (s : Bool) (J : TwoWays.Joint2) :
    gainPair s (joint n J) = joint n (gainPair s J) := by
  cases s <;> simp [gainPair,joint,num,TwoWays.cmul]

theorem localized (n : ℤ × ℤ) (p q : V3) (J : TwoWays.Joint2) :
    onlyAtJ p q (joint n J) = field n (onlyAtJ p q J) := by
  funext a b
  by_cases h : a=p ∧ b=q <;> simp [onlyAtJ,field,h,joint,num,TwoWays.cmul,zeroJ]

private theorem scaled_way (n : ℤ × ℤ) (w s : Bool) (p : V3) (F : JField) :
    madeF w p s (field n F) = field n (madeF w p s F) := by
  funext a b
  cases w <;> cases s <;> by_cases h : a=p <;> by_cases e : b=p <;>
    simp [madeF,madeFirstF,madeSecondF,h,e,field,joint,num,TwoWays.cmul,TwoWays.gainFirst,TwoWays.gainSecond,
      MarkWorld.partOn,zeroJ]

private theorem side (n : ℤ × ℤ) (hn : n ≠ (0,0)) (s : Bool) (v : Num4) :
    MarkWorld.SideOpen s (num n v) ↔ MarkWorld.SideOpen s v := by
  rw [num,TwoWays.a_side_of_a_multiple_is_open_iff]
  have h : n.1 ≠ 0 ∨ n.2 ≠ 0 := by
    by_cases h : n.1 = 0
    · exact Or.inr (fun g => hn (Prod.ext h g))
    · exact Or.inl h
  simp [h]

private theorem nz (n : ℤ × ℤ) (hn : n ≠ (0,0)) (v : Num4) :
    num n v ≠ ⟨0,0,0,0⟩ ↔ v ≠ ⟨0,0,0,0⟩ := by
  rw [TwoWays.something_is_held_iff_a_side_is_open,TwoWays.something_is_held_iff_a_side_is_open,
    side n hn,side n hn]

private theorem accessible (n : ℤ × ℤ) (hn : n ≠ (0,0)) (w s : Bool) (p : V3) (F : JField) :
    openAt w p s (field n F) ↔ openAt w p s F := by
  cases w <;> cases s <;>
    simp [openAt,openFirstAt,openSecondAt,TwoWays.firstOpen,TwoWays.secondOpen,
      field,joint,nz n hn,side n hn]

private theorem pair_accessible (n : ℤ × ℤ) (hn : n ≠ (0,0)) (p : V3) (s : Bool) (F : JField) :
    openPairAt p s (field n F) ↔ openPairAt p s F := by
  change gainPair s (joint n _) ≠ zeroJ ↔ _
  rw [project]
  have eq0 (v : Num4) : num n v = ⟨0,0,0,0⟩ ↔ v = ⟨0,0,0,0⟩ := not_iff_not.mp (nz n hn v)
  simp [openPairAt,pairOpen,joint,zeroJ,Prod.ext_iff,eq0]

private theorem fragment (n : ℤ × ℤ) (hn : n ≠ (0,0)) {g h : Ctx} (f : Fr g h) (x : St g) :
    (runs f (state n x) ↔ runs f x) ∧ act f (state n x) = state n (act f x) := by
  cases f with
  | marks a f => cases f <;> exact ⟨Iff.rfl,rfl⟩
  | knockBoth g => exact ⟨Iff.rfl,Prod.ext (Prod.ext rfl (turn n _)) rfl⟩
  | grid b f =>
    cases f with
    | rd | rdPair => exact ⟨Iff.rfl,rfl⟩
    | tick1 => exact ⟨Iff.rfl,Prod.ext (Prod.ext rfl (tick n _ _).1) rfl⟩
    | tick2 => exact ⟨Iff.rfl,Prod.ext (Prod.ext rfl (tick n _ _).2) rfl⟩
    | mk w p s => exact ⟨accessible n hn w s p _,Prod.ext (Prod.ext rfl (scaled_way n w s p _)) rfl⟩
    | mkPair p s =>
      refine ⟨pair_accessible n hn p s _,Prod.ext (Prod.ext rfl ?_) rfl⟩
      change onlyAtJ p p (gainPair s (joint n _)) = field n (onlyAtJ p p _)
      rw [project,localized]

theorem word (n : ℤ × ℤ) (hn : n ≠ (0,0)) {g h : Ctx} (w : Word Fr g h) (x : St g) :
    (∃ z, Executes step w (state n x) z) ↔ ∃ y, Executes step w x y := by
  induction w with
  | nil => exact ⟨fun _ => ⟨x,rfl⟩,fun _ => ⟨state n x,rfl⟩⟩
  | cons f u ih =>
    have a := fragment n hn f x
    constructor
    · rintro ⟨z,m,⟨hg,rfl⟩,tail⟩
      rw [a.2] at tail
      obtain ⟨y,hy⟩ := (ih (act f x)).mp ⟨z,tail⟩
      exact ⟨y,act f x,⟨a.1.mp hg,rfl⟩,hy⟩
    · rintro ⟨y,m,⟨hg,rfl⟩,tail⟩
      obtain ⟨z,hz⟩ := (ih (act f x)).mpr ⟨y,tail⟩
      rw [← a.2] at hz
      exact ⟨z,act f (state n x),⟨a.1.mpr hg,rfl⟩,hz⟩

theorem profile (C : NNReal) (n : ℤ × ℤ) (hn : n ≠ (0,0)) {g : Ctx} (x : St g) :
    InClass C g (state n x) = InClass C g x := by
  funext w
  exact propext (and_congr_left fun _ => word n hn w.2 x)

theorem physical (C : NNReal) (n : ℤ × ℤ) (hn : n ≠ (0,0)) {g : Ctx} (x : St g) :
    APFB01.physicalClass (InClass C g) (state n x) = APFB01.physicalClass (InClass C g) x :=
  Quot.sound (profile C n hn x)

#print axioms physical
#print axioms word
#print axioms profile
end APFOne.CornerScalar
