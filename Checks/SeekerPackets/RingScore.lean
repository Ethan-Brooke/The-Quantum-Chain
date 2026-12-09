import RingProbe

set_option autoImplicit false
namespace Seeker.RingTest
open APFOne.FamilyOnTheRing APFSib.UnitWays APFMark.Inside APFPaper6.TurnRule3
open APFPaper5.K1.SideAndRing

def cross (c d : Ctx2) : ℤ :=
  ∑ v, ∑ w, waysOf c v * overlapU v w * waysOf d w

theorem crossSigns (c d : Ctx2) : cross c d =
    (signZ (c.1.2 3) * signZ (d.1.2 3) + signZ (c.1.2 7) * signZ (d.1.2 7)) +
    (signZ (c.2.2 3) * signZ (d.2.2 3) + signZ (c.2.2 7) * signZ (d.2.2 7)) := by
  have inner (v : UWay) :
      (∑ w, waysOf c v * overlapU v w * waysOf d w) =
        waysOf c v * (overlapU v (true,readD d.1) + overlapU v (false,readD d.2)) := by
    simp [waysOf,readD,single,mul_add, mul_ite,Finset.sum_add_distrib]
  unfold cross
  simp_rw [inner]
  simp [waysOf,single,add_mul,ite_mul,Finset.sum_add_distrib,overlapU,readD]

theorem countPair (c d : Ctx2) : countTwo overlapU [c,d] =
    (cross c c + cross c d) + (cross d c + cross d d) := by
  simp [countTwo,cross]

theorem sameTest :
    countTwo overlapU F = 4 ∧ countTwo overlapU G = 4 ∧
    countTwo overlapU (run F) = 8 ∧ countTwo overlapU (run G) = 0 := by
  obtain ⟨_,_,f,g,_,_⟩ := outcomes
  rw [f,g]
  simp only [F,G,countPair,crossSigns]
  decide

theorem noNumberController : ¬ ∃ k : Num4 → ℤ, ∀ L, ready L →
    countTwo overlapU (run L) = k (N L) := by
  rintro ⟨k,h⟩
  have hf := h F inputsReady.1
  have hg := h G inputsReady.2
  rw [sameTest.2.2.1, outcomes.1] at hf
  rw [sameTest.2.2.2, outcomes.2.1] at hg
  omega

end Seeker.RingTest
