import SettledRest
import FullLinkedService
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (gainPair zeroJ JField)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.IndependentInlet (Amp emit landed transport analysed_by_flight)
open Seeker.RingTest Seeker.Core Seeker.Settled
namespace Seeker.Contact

-- Independent, local input encodings only. No encoder sees the other ring.
def pole (x : D) : Bool := x.1 == x.2
def send (x : D) : Amp := (0, if pole x then 1 else -1)

theorem sideBit (z : APFPaper5.K1.SideAndRing.St) (h : APFPaper5.K1.SideAndRing.held z) :
    pole (readD z) = z.1 := by
  rw [← Seeker.Core.normal z h]
  generalize readD z = x
  obtain ⟨i,j⟩ := x
  cases i <;> cases j <;> rfl

theorem localSign (x : D) :
    send x = (0, APFMark.Inside.signZ x.1 * APFMark.Inside.signZ x.2) ∧
    send (J x) = -send x ∧ send (rev x) = send x := by
  obtain ⟨i,j⟩ := x
  cases i <;> cases j <;> decide

theorem sideIff (x y : D) : pole x = pole y ↔ evenPair x y := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,l⟩ := y
  unfold evenPair
  cases i <;> cases j <;> cases k <;> cases l <;> decide

def selects (f g : D → Amp) : Prop := ∀ x y, f x + g y ≠ 0 ↔ evenPair x y

theorem localWorks : selects send send := by
  intro x y
  rw [← sideIff]
  unfold send
  cases pole x <;> cases pole y <;> decide

-- Characterization, allowing different sources and arbitrary Gaussian amplitudes.
theorem forced (f g : D → Amp) (h : selects f g) :
    f a ≠ f b ∧ (∀ x, f x = if pole x then f a else f b) ∧
    (∀ y, g y = if pole y then -f b else -f a) := by
  have dark (x y : D) (k : pole x ≠ pole y) : g y = - f x := by
    have e : f x + g y = 0 := by
      by_contra ne
      exact k ((sideIff x y).mpr ((h x y).mp ne))
    exact eq_neg_of_add_eq_zero_left ((add_comm (g y) (f x)).trans e)
  have e : f a ≠ f b := by
    intro eq
    have yes := (h a a).mpr ((sideIff a a).mp rfl)
    rw [dark b a (by decide),eq,add_neg_cancel] at yes
    exact yes rfl
  refine ⟨e,?_,?_⟩
  · intro x
    cases u : pole x
    · exact neg_injective ((dark x a (by rw [u]; decide)).symm.trans (dark b a (by decide)))
    · exact neg_injective ((dark x b (by rw [u]; decide)).symm.trans (dark a b (by decide)))
  · intro y
    cases u : pole y
    · exact dark a y (by rw [u]; decide)
    · exact dark b y (by rw [u]; decide)

theorem oppositeBright (f g : D → Amp) (h : selects f g) :
    f a + g a = -(f b + g b) ∧ f a + g a ≠ f b + g b := by
  obtain ⟨ne,_,k⟩ := forced f g h
  rw [k a,k b]
  change f a + -f b = -(f b + -f a) ∧ f a + -f b ≠ f b + -f a
  constructor
  · simp
  · intro e
    apply ne
    have u := congrArg Prod.fst e
    have v := congrArg Prod.snd e
    simp at u v
    exact Prod.ext (by omega) (by omega)

theorem noSignedLinear (f g : D → Amp) (odd : ∀ x, f (rev x) = -f x) :
    ¬ selects f g := by
  intro h
  obtain ⟨ne,k,_⟩ := forced f g h
  have kill (x : D) (e : f (rev x) = f x) : f x = 0 := by
    have u := congrArg Prod.fst (e.symm.trans (odd x))
    have v := congrArg Prod.snd (e.symm.trans (odd x))
    simp at u v
    exact Prod.ext (by change (f x).1 = 0; omega) (by change (f x).2 = 0; omega)
  exact ne ((kill a (k (rev a))).trans (kill b (k (rev b))).symm)

end Seeker.Contact
