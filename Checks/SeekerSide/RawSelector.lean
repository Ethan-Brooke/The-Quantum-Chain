import CommonCarrier
import Mathlib.Algebra.BigOperators.Finprod

set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 4000000
noncomputable section
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.OccupiedFlight APFOne.TurnWriter
open APFOne.TicksBeforePair (site low high)
namespace APFOne.RawSelector
abbrev Loc := V3 × V3
abbrev Joint := TwoWays.Joint2

def square (n : Num4) := n.r^2+n.x^2+n.y^2+n.z^2
def size (j : Joint) := square j.1 + square j.2
def mass (F : JField) : ℤ := ∑ᶠ (z : Loc), size (F z.1 z.2)
def Sparse (F : JField) := {z : Loc | F z.1 z.2 ≠ zeroJ}.Finite

private theorem finite_read {F : JField} (h : Sparse F) (v : Joint → ℤ) (zero : v zeroJ = 0) :
    (fun z : Loc => v (F z.1 z.2)).HasFiniteSupport := by
  apply h.subset
  intro z nz eq
  exact nz ((congrArg v eq).trans zero)

private def motion (k : Fin 3) : V3 ≃ V3 where
  toFun := MarkGrid.behind k
  invFun := MarkGrid.ahead k
  left_inv p := by rcases p with ⟨a,b,c⟩; fin_cases k <;> simp [MarkGrid.ahead,MarkGrid.behind]
  right_inv p := by rcases p with ⟨a,b,c⟩; fin_cases k <;> simp [MarkGrid.ahead,MarkGrid.behind]

private def shift (way : Bool) (k : Fin 3) : Loc ≃ Loc :=
  if way then (motion k).prodCongr (Equiv.refl _) else (Equiv.refl _).prodCongr (motion k)

def tick : Bool → Fin 3 → JField → JField
  | true => tickFirst
  | false => tickSecond

private def side (way front : Bool) (j : Joint) : ℤ :=
  let a := if way then swapJ j else j
  let v := MarkWorld.relay a.1
  let w := MarkWorld.relay a.2
  if front then v.y^2+v.z^2+w.y^2+w.z^2 else v.r^2+v.x^2+w.r^2+w.x^2

private theorem parts (way : Bool) (j : Joint) :
    side way false j + side way true j = size j + size j := by
  cases way <;> simp [side,size,square,MarkWorld.relay,swapJ] <;> ring

private theorem tick_size (way : Bool) (k : Fin 3) (F : JField) (z : Loc) :
    size ((tick way k F) z.1 z.2) =
      side way false (F ((shift way k) z).1 ((shift way k) z).2) +
      side way true (F ((shift way k).symm z).1 ((shift way k).symm z).2) := by
  cases way <;> simp [tick,tickFirst,tickSecond,size,square,side,shift,motion,
    swapJ,MarkGrid.tickField,MarkWorld.relay]
  all_goals ring

private theorem sparse_tick {F : JField} (h : Sparse F) (way : Bool) (k : Fin 3) :
    Sparse (tick way k F) := by
  let e := shift way k
  apply ((h.preimage e.injective.injOn).union (h.preimage e.symm.injective.injOn)).subset
  intro z nz
  by_contra absent
  change ¬ (F (e z).1 (e z).2 ≠ zeroJ ∨ F (e.symm z).1 (e.symm z).2 ≠ zeroJ) at absent
  push Not at absent
  obtain ⟨l,r⟩ := absent
  apply nz
  cases way with
  | false =>
    change F z.1 (MarkGrid.behind k z.2) = zeroJ at l
    change F z.1 (MarkGrid.ahead k z.2) = zeroJ at r
    simp [tick,tickSecond,MarkGrid.tickField,MarkWorld.relay,l,r,zeroJ]
  | true =>
    change F (MarkGrid.behind k z.1) z.2 = zeroJ at l
    change F (MarkGrid.ahead k z.1) z.2 = zeroJ at r
    simp [tick,tickFirst,MarkGrid.tickField,swapJ,MarkWorld.relay,l,r,zeroJ]

theorem tick_mass {F : JField} (h : Sparse F) (way : Bool) (k : Fin 3) :
    mass (tick way k F) = mass F + mass F := by
  let e := shift way k
  let u := fun z : Loc => side way false (F z.1 z.2)
  let v := fun z : Loc => side way true (F z.1 z.2)
  have hu : u.HasFiniteSupport := finite_read h _ (by cases way <;> rfl)
  have hv : v.HasFiniteSupport := finite_read h _ (by cases way <;> rfl)
  have hF := finite_read h size (by rfl)
  have huc : (fun z => u (e z)).HasFiniteSupport := hu.preimage e.injective.injOn
  have hvc : (fun z => v (e.symm z)).HasFiniteSupport := hv.preimage e.symm.injective.injOn
  unfold mass
  calc
    _ = ∑ᶠ z, (u (e z) + v (e.symm z)) := finsum_congr (tick_size way k F)
    _ = (∑ᶠ z, u z) + (∑ᶠ z, v z) := by rw [finsum_add_distrib huc hvc, finsum_comp_equiv e, finsum_comp_equiv e.symm]
    _ = ∑ᶠ z, (u z + v z) := (finsum_add_distrib hu hv).symm
    _ = ∑ᶠ (z : Loc), (size (F z.1 z.2) + size (F z.1 z.2)) := finsum_congr fun z => parts way _
    _ = _ := finsum_add_distrib hF hF

private theorem turned (F : JField) : mass (turnField F) = mass F := by
  apply finsum_congr
  intro z
  simp [turnField,turnJ,APFOne.uTurn,turnInPlace,qmul,size,square]
  ring

private theorem sparse_turn {F : JField} (h : Sparse F) : Sparse (turnField F) := by
  apply h.subset
  intro z nz eq
  exact nz ((congrArg turnJ eq).trans (by rfl))

private theorem mass_pos (F : JField) : 0 ≤ mass F := by
  apply finsum_nonneg
  intro z
  unfold size square
  positivity

private def Blank {g : Ctx} (x : St g) := ∀ i, x.1.1 i = false

private theorem made_not_blank (c : GCtx) (b : MCtx) (w : Bool) (p : V3) (s : Bool) (x : St (c,b)) :
    ¬ Blank (act (.grid b (.mk c w p s)) x) := by
  intro h
  have bad := h (TiedGrid.wayRec w c p s)
  change Function.update x.1.1 (TiedGrid.wayRec w c p s) true _ = false at bad
  simp at bad

private theorem pair_not_blank (c : GCtx) (b : MCtx) (p : V3) (s : Bool) (x : St (c,b)) :
    ¬ Blank (act (.grid b (.mkPair c p s)) x) := by
  intro h
  have bad := h (TiedGrid.pairRec c p s)
  change Function.update x.1.1 (TiedGrid.pairRec c p s) true _ = false at bad
  simp at bad

private theorem blank_before {g h : Ctx} (f : Fr g h) (x : St g) :
    Blank (act f x) → Blank x := by
  intro hx
  cases f with
  | marks | knockBoth => exact hx
  | grid b f =>
    cases f with
    | mk w p s => exact False.elim (made_not_blank _ _ _ _ _ _ hx)
    | mkPair p s => exact False.elim (pair_not_blank _ _ _ _ _ hx)
    | rd | rdPair | tick1 | tick2 => exact hx

private theorem word_blank_before {g h : Ctx} (w : Word Fr g h) (x : St g) (y : St h)
    (go : Executes step w x y) (blank : Blank y) : Blank x := by
  induction w with
  | nil => exact go ▸ blank
  | cons f tail ih =>
    obtain ⟨_,⟨_,rfl⟩,rest⟩ := go
    exact blank_before f x (ih _ y rest blank)

private theorem blank_frag {g h : Ctx} (f : Fr g h) (x : St g) (blank : Blank (act f x))
    (H : Sparse x.1.2) :
    Sparse (act f x).1.2 ∧ (mass (act f x).1.2 = mass x.1.2 ∨ mass (act f x).1.2 = mass x.1.2 + mass x.1.2) := by
  cases f with
  | marks => exact ⟨H,Or.inl rfl⟩
  | knockBoth => exact ⟨sparse_turn H,Or.inl (turned _)⟩
  | grid b f =>
    cases f with
    | rd | rdPair => exact ⟨H,Or.inl rfl⟩
    | mk w p s => exact False.elim (made_not_blank _ _ _ _ _ _ blank)
    | mkPair p s => exact False.elim (pair_not_blank _ _ _ _ _ blank)
    | tick1 =>
      exact ⟨sparse_tick H true _,Or.inr (tick_mass H true _)⟩
    | tick2 =>
      exact ⟨sparse_tick H false _,Or.inr (tick_mass H false _)⟩

/-- With the final grid ledger empty, every executed word leaves at least its input's
total integer squared amplitude. This statement does not impose a bound on the word's cost. -/
theorem blank_word {g h : Ctx} (w : Word Fr g h) (x : St g) (y : St h)
    (go : Executes step w x y) (blank : ∀ i, y.1.1 i = false) (H : Sparse x.1.2) :
    Sparse y.1.2 ∧ ∃ t : ℕ, mass y.1.2 = 2^t * mass x.1.2 := by
  induction w with
  | nil => subst y; exact ⟨H,0,by simp⟩
  | cons f tail ih =>
    obtain ⟨_,⟨_,rfl⟩,rest⟩ := go
    obtain ⟨H',first⟩ := blank_frag f x (word_blank_before tail _ y rest blank) H
    obtain ⟨H'',n,last⟩ := ih _ y rest blank H'
    rcases first with same | twice
    · exact ⟨H'',n,last.trans (congrArg (fun t => 2^n * t) same)⟩
    · refine ⟨H'',n+1,?_⟩
      rw [last,twice,pow_succ]; ring

private def corners : Finset V3 := {site,low,high,GeometricPackets.corner (-1) 1 1,
    GeometricPackets.corner 1 (-1) (-1),GeometricPackets.corner (-1) 1 (-1),GeometricPackets.corner 1 1 (-1)}

private theorem source_box (A B : GeometricPackets.Amp) :
    {z : Loc | GeometricPackets.source A B z.1 z.2 ≠ zeroJ} ⊆ ↑(corners.product corners) := by
  rintro ⟨p,q⟩ nz
  change (p,q) ∈ corners.product corners
  apply (Finset.mem_product (s := corners) (t := corners) (p := (p,q))).mpr
  change p ∈ corners ∧ q ∈ corners
  by_contra absent
  simp only [corners,Finset.mem_insert,Finset.mem_singleton] at absent
  apply nz
  simp only [GeometricPackets.source,GeometricPackets.offset,GeometricPackets.aligned]
  split_ifs <;> first | rfl | tauto

private theorem source_sparse (A B : GeometricPackets.Amp) : Sparse (GeometricPackets.source A B) :=
  (corners.product corners).finite_toSet.subset (source_box A B)

theorem seed_mass : mass GeometricService.source = 32 := by
  rw [mass,finsum_eq_finsetSum_of_support_subset _ (s := corners.product corners)]
  · decide +kernel
  · intro z nz
    apply source_box _ _
    intro empty
    exact nz ((congrArg size empty).trans (by rfl))

theorem arrival_mass (r : Bool) : mass (SixContributors.raw r) = 256 := by
  have base := source_sparse (1,1) (1,1)
  let way := r
  have h1 := sparse_tick base way 1
  have h2 := sparse_tick h1 way 2
  have same : SixContributors.raw r = tick way 0 (tick way 2 (tick way 1 GeometricService.source)) := by
    cases r <;> rfl
  rw [same,tick_mass h2,tick_mass h1,tick_mass base,seed_mass]; decide

private theorem arrival_sparse (r : Bool) : Sparse (SixContributors.raw r) := by
  cases r with
  | false => exact sparse_tick (sparse_tick (sparse_tick (source_sparse _ _) false _) false _) false _
  | true => exact sparse_tick (sparse_tick (sparse_tick (source_sparse _ _) true _) true _) true _

private theorem finite_half {F : JField} (hf : Sparse F) :
    Sparse (RemotePartition.keepField F) ∧ Sparse (RemotePartition.takeField F) := by
  constructor <;> apply hf.subset <;> intro z nz eq <;> apply nz
  · simp [RemotePartition.keepField,eq]
  · simp [RemotePartition.takeField,eq]

private theorem mass_split {F : JField} (hf : Sparse F) :
    mass F = mass (RemotePartition.keepField F) + mass (RemotePartition.takeField F) := by
  rw [mass,mass,mass,← finsum_add_distrib (finite_read (finite_half hf).1 size rfl)
    (finite_read (finite_half hf).2 size rfl)]
  apply finsum_congr
  intro z
  by_cases h : (z.1,z.2) ∈ RemotePartition.apertures <;>
    simp [RemotePartition.keepField,RemotePartition.takeField,h,size,square,zeroJ]

theorem moved_mass (r : Bool) : mass (RemotePartition.takeField (SixContributors.raw r)) = 16 := by
  rw [mass,finsum_eq_finsetSum_of_support_subset _ (s := RemotePartition.apertures.toFinset)]
  · cases r <;> decide +kernel
  · intro z h
    change z ∈ RemotePartition.apertures.toFinset
    rw [List.mem_toFinset]
    by_contra off
    apply h
    change size (if (z.1,z.2) ∈ RemotePartition.apertures then _ else zeroJ) = 0
    rw [if_neg off]; rfl

/-- Removing the actual four occupied entries (six listed cells, eight labels in the
union of both routes) and retaining the remainder drops mass by exactly sixteen. -/
theorem retained_mass (r a : Bool) : mass (WriterBoundary.arrival r a).1.2 =
    mass (RemotePartition.keep (WriterBoundary.arrival r a)).1.2 + 16 := by
  change mass _ = mass (RemotePartition.keepField _) + 16
  rw [SixContributors.source_field]
  exact (mass_split (arrival_sparse r)).trans (by rw [moved_mass])

/-- Even allowing a fresh choice of source-local word on every actual trial,
there is no execution that reaches the exact book-preserving retained source
while the four occupied amplitudes have been removed to the register. -/
theorem no_source_word (r a : Bool) {h : Ctx} (w : Word Fr gTwo h) (y : St h)
    (go : Executes step w (WriterBoundary.arrival r a) y) (book : ∀ i, y.1.1 i = false) :
    y.1.2 ≠ (RemotePartition.keep (WriterBoundary.arrival r a)).1.2 := by
  intro same
  have sparse : Sparse (WriterBoundary.arrival r a).1.2 := by rw [SixContributors.source_field]; exact arrival_sparse _
  obtain ⟨n,eq⟩ := (blank_word w _ y go book sparse).2
  have pos : (1 : ℤ) ≤ 2^n := by
    have power : (0 : ℤ) < 2^n := by positivity
    omega
  have inc := mul_le_mul_of_nonneg_right pos (mass_pos (WriterBoundary.arrival r a).1.2)
  rw [one_mul,← eq,same] at inc
  have diff := retained_mass r a
  omega

/-- Choosing another word before the original preparation does not evade the loss.
Every blank-ledger output of the unmodified common seed has mass divisible by 32,
while the required remainder on either arrival has mass 240. -/
theorem no_earlier_word (r a : Bool) {h : Ctx} (w : Word Fr gTwo h) (y : St h)
    (go : Executes step w (RouteService.start GeometricService.source) y) (book : ∀ i, y.1.1 i = false) :
    y.1.2 ≠ (RemotePartition.keep (WriterBoundary.arrival r a)).1.2 := by
  intro eq
  obtain ⟨n,scale⟩ := (blank_word w _ y go book (source_sparse _ _)).2
  change mass y.1.2 = 2^n * mass GeometricService.source at scale
  rw [eq,seed_mass] at scale
  have diff := retained_mass r a
  rw [SixContributors.source_field,arrival_mass] at diff
  omega

/-- Both exact starting points and the original owner remainder, under the actual native interpreter. -/
theorem exact_remainder (r a : Bool) (w : Word Fr gTwo gTwo) :
    ¬ Executes step w (WriterBoundary.arrival r a) (RemotePartition.keep (WriterBoundary.arrival r a)) ∧
    ¬ Executes step w (RouteService.start GeometricService.source) (RemotePartition.keep (WriterBoundary.arrival r a)) := by
  have book : ∀ i, (RemotePartition.keep (WriterBoundary.arrival r a)).1.1 i = false := fun _ => rfl
  exact ⟨fun go => no_source_word r a w _ go book rfl, fun go => no_earlier_word r a w _ go book rfl⟩

end APFOne.RawSelector
#print axioms APFOne.RawSelector.tick_mass
#print axioms APFOne.RawSelector.blank_word
#print axioms APFOne.RawSelector.seed_mass
#print axioms APFOne.RawSelector.arrival_mass
#print axioms APFOne.RawSelector.moved_mass
#print axioms APFOne.RawSelector.retained_mass
#print axioms APFOne.RawSelector.no_source_word
#print axioms APFOne.RawSelector.no_earlier_word

#print axioms APFOne.RawSelector.exact_remainder
