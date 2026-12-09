import ReturnContrast
import ReturnSeries
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (gainPair zeroJ JField)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.IndependentInlet (Amp emit landed transport analysed_by_flight)
open Seeker.RingTest Seeker.Core Seeker.Settled
open Seeker.Contact (pole Memory send sideIff)
open APFPaper6.TwoWaysGrid (pairF tickFirst tickSecond
  the_rule_for_the_first_way_carries_a_pair_as_a_pair
  the_rule_for_the_second_way_carries_a_pair_as_a_pair)
open Seeker.Origin
open Seeker.Ancestry
open APFMark.Inside (twoModulators)
open Seeker.After
open APFPaper6.TwoWaysGrid (onlyAtJ)
open Seeker.Return
namespace Seeker.Control


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

/-- The grid calculation for any proposed word, ignoring every guard.
    Only successful executions are identified with this calculation. -/
def projectStep {g h : Ctx} (f : Fr g h) : TiedGrid.St → TiedGrid.St :=
  match f with
  | .grid _ k => TiedGrid.act k
  | .marks _ _ => id
  | .knockBoth _ => fun z => (z.1,turnField z.2)

def projectGrid {g h : Ctx} (w : Word Fr g h) : TiedGrid.St → TiedGrid.St :=
  match w with
  | .nil _ => id
  | .cons f v => fun z => projectGrid v (projectStep f z)

theorem projected {g h : Ctx} (w : Word Fr g h) {s : St g} {t : St h}
    (ok : Executes step w s t) : t.1 = projectGrid w s.1 := by
  induction w with
  | nil => cases ok; rfl
  | cons f v ih =>
    obtain ⟨_,⟨_,rfl⟩,tail⟩ := ok
    rw [ih tail]
    cases f <;> rfl

theorem everyCut {g h k : Ctx} (u : Word Fr g h) (v : Word Fr h k)
    {s t : St g} {a b : St k} (same : s.1 = t.1)
    (left : Executes step (u.append v) s a) (right : Executes step (u.append v) t b) :
    ∃ x y : St h, Executes step u s x ∧ Executes step u t y ∧
      Executes step v x a ∧ Executes step v y b ∧ x.1 = y.1 ∧
      ∀ {j : GCtx} (z : Word TiedGrid.Fr h.1 j) (r : TiedGrid.St),
        Executes (Raw := fun _ => TiedGrid.St) TiedGrid.step z x.1 r ↔ Executes (Raw := fun _ => TiedGrid.St) TiedGrid.step z y.1 r := by
  obtain ⟨x,l,m⟩ := (executes_append step _ _ _ _).mp left
  obtain ⟨y,r,n⟩ := (executes_append step _ _ _ _).mp right
  have e := ResponseDependence.same_grid_after_response u same l r
  refine ⟨x,y,l,r,m,n,e,?_⟩
  intros
  rw [e]

theorem noWriterSwitch :
    ¬ ∃ w : Word Fr gTwo gTwo, ∀ i j : Bool, ∃ u : St gTwo,
      Executes step w (past i j) u ∧ (runs (writer site) u ↔ i ≠ j) := by
  rintro ⟨w,works⟩
  obtain ⟨a,ha,yes⟩ := works true false
  obtain ⟨b,hb,no⟩ := works false false
  have e := ResponseDependence.same_grid_after_response w (x := past true false)
    (y := past false false) rfl ha hb
  have on := yes.mpr (by decide)
  apply (no.mp _) rfl
  change gainPair false (b.1.2 site site) ≠ zeroJ
  rw [← e]
  exact on

end Seeker.Control
