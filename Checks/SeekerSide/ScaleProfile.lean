import InstalledBoundary

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid

namespace APFOne.ScaleProfile

def num (n : ℤ) (a : Num4) : Num4 := ⟨n*a.r,n*a.x,n*a.y,n*a.z⟩
def joint (n : ℤ) (J : TwoWays.Joint2) : TwoWays.Joint2 := (num n J.1,num n J.2)
def field (n : ℤ) (F : JField) : JField := fun p q => joint n (F p q)
def state (n : ℤ) {g : Ctx} (x : St g) : St g := ((x.1.1,field n x.1.2),x.2)

theorem tick (n : ℤ) (k : Fin 3) (F : JField) :
    tickFirst k (field n F) = field n (tickFirst k F) ∧
    tickSecond k (field n F) = field n (tickSecond k F) := by
  constructor <;> funext p q <;> apply Prod.ext <;> apply Num4.ext <;>
    simp [field,joint,num,tickFirst,tickSecond,swapJ,MarkGrid.tickField,MarkWorld.relay] <;> ring

theorem turn (n : ℤ) (F : JField) : turnField (field n F) = field n (turnField F) := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;> simp [field,joint,num,turnField,turnJ,turnInPlace,uTurn,qmul]

theorem project (n : ℤ) (s : Bool) (J : TwoWays.Joint2) :
    gainPair s (joint n J) = joint n (gainPair s J) := by
  cases s <;> simp [gainPair,joint,num]

theorem localized (n : ℤ) (p q : V3) (J : TwoWays.Joint2) :
    onlyAtJ p q (joint n J) = field n (onlyAtJ p q J) := by
  funext a b
  by_cases h : a=p ∧ b=q <;> simp [onlyAtJ,field,h,joint,num,zeroJ]

private theorem scaled_way (n : ℤ) (w s : Bool) (p : V3) (F : JField) :
    madeF w p s (field n F) = field n (madeF w p s F) := by
  funext a b
  cases w <;> cases s <;> by_cases h : a=p <;> by_cases e : b=p <;>
    simp [madeF,madeFirstF,madeSecondF,h,e,field,joint,num,TwoWays.gainFirst,TwoWays.gainSecond,
      MarkWorld.partOn,zeroJ]

private theorem accessible (n : ℤ) (hn : n ≠ 0) (w s : Bool) (p : V3) (F : JField) :
    openAt w p s (field n F) ↔ openAt w p s F := by
  cases w <;> cases s <;>
    simp [openAt,openFirstAt,openSecondAt,TwoWays.firstOpen,TwoWays.secondOpen,MarkWorld.SideOpen,
      field,joint,num,Num4.ext_iff,mul_eq_zero,hn]

private theorem pair_accessible (n : ℤ) (hn : n ≠ 0) (p : V3) (s : Bool) (F : JField) :
    openPairAt p s (field n F) ↔ openPairAt p s F := by
  cases s <;> simp [openPairAt,pairOpen,gainPair,field,joint,num,zeroJ,Num4.ext_iff,mul_eq_zero,hn]

private theorem fragment (n : ℤ) (hn : n ≠ 0) {g h : Ctx} (f : Fr g h) (x : St g) :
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

theorem word (n : ℤ) (hn : n ≠ 0) {g h : Ctx} (w : Word Fr g h) (x : St g) :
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

theorem profile (C : NNReal) (n : ℤ) (hn : n ≠ 0) {g : Ctx} (x : St g) :
    InClass C g (state n x) = InClass C g x := by
  funext w
  exact propext (and_congr_left fun _ => word n hn w.2 x)

theorem physical (C : NNReal) (n : ℤ) (hn : n ≠ 0) {g : Ctx} (x : St g) :
    APFB01.physicalClass (InClass C g) (state n x) = APFB01.physicalClass (InClass C g) x :=
  Quot.sound (profile C n hn x)

#print axioms physical
#print axioms word
#print axioms profile
end APFOne.ScaleProfile
