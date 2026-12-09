import Theorems.Thm_APFClosedWorld_under_calls_44_and_45_as_named_hypotheses_if_each_occupant_step_rests_or_reenters_its_marks_closure_holds_at_a_place_the_second_clause_follows_and_rest_is_needed
import CorePlace

set_option autoImplicit false
set_option maxHeartbeats 1600000
open APFClosedWorld.Occupant
namespace Seeker.RowBridge

theorem fourOnly : ∀ a b c d e : Bool × Bool,
    a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e →
    c ≠ d → c ≠ e → d ≠ e → False := by
  intro a b c d e ab ac ad ae bc bd be cd ce de
  have sub : ({a,b,c,d,e} : Finset (Bool × Bool)) ⊆
      {(false,false),(false,true),(true,false),(true,true)} := by
    rintro ⟨(_|_),(_|_)⟩ _ <;> decide
  have low : ({a,b,c,d,e} : Finset (Bool × Bool)).card = 5 := by
    have na : a ∉ ({b,c,d,e} : Finset (Bool × Bool)) := by simp [ab,ac,ad,ae]
    have nb : b ∉ ({c,d,e} : Finset (Bool × Bool)) := by simp [bc,bd,be]
    have nc : c ∉ ({d,e} : Finset (Bool × Bool)) := by simp [cd,ce]
    have nd : d ∉ ({e} : Finset (Bool × Bool)) := by simp [de]
    rw [Finset.card_insert_of_notMem na,Finset.card_insert_of_notMem nb,
      Finset.card_insert_of_notMem nc,Finset.card_insert_of_notMem nd,Finset.card_singleton]
  have bound := Finset.card_le_card sub
  rw [low] at bound
  exact (by decide : ¬ 5 ≤ ({(false,false),(false,true),(true,false),(true,true)} :
    Finset (Bool × Bool)).card) bound

/-- The same transition on outputs must preserve AND reflect equality.
The two traces would force five different outputs at this one place. -/
theorem fiveRequired {X : Type} (out : X → Bool × Bool) (f : X → X)
    (exactStep : ∀ x y, out (f x) = out (f y) ↔ out x = out y)
    (test : X → Prop) (observes : ∀ x y, out x = out y → (test x ↔ test y))
    (x y : X) (x0 : test x) (y0 : test y) (x1 : ¬ test (f x)) (y1 : ¬ test (f y))
    (x2 : test (f (f x))) (y2 : ¬ test (f (f y))) : False := by
  have diff {u v : X} (a : test u) (b : ¬ test v) : out u ≠ out v :=
    fun h => b ((observes u v h).mp a)
  have mid : out (f x) ≠ out (f y) :=
    fun h => diff x2 y2 ((exactStep _ _).mpr h)
  exact fourOnly (out x) (out y) (out (f x)) (out (f y)) (out (f (f y)))
    (fun h => mid ((exactStep _ _).mpr h))
    (diff x0 x1) (diff x0 y1) (diff x0 y2) (diff y0 x1) (diff y0 y1) (diff y0 y2)
    mid (fun h => diff x0 y1 ((exactStep _ _).mp h))
    (fun h => diff y0 y1 ((exactStep _ _).mp h))

theorem scheduleExact {X K : Type} (P : Place X K) (ok : OccupantSteps P)
    (σ : Nat → K) (t : Nat) (x y : X) :
    P.out (P.run σ x t) = P.out (P.run σ y t) ↔ P.out x = P.out y := by
  constructor
  · intro he
    by_contra ne
    exact (a_held_difference_is_never_lost P ok σ x y ne t) he
  · intro he
    exact marks_along_a_future_are_read_off_the_marks P ok.steered_by_marks σ x y he t

end Seeker.RowBridge
