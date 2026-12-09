import CouplingReal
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
open Seeker.FieldGate
open Seeker.Dispatch
open Seeker.Order
open Seeker.Interference
open APFPaper6.TwoWaysGrid (swapJ)
open Seeker.MarkPhase
namespace Seeker.Coupling


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

open WriterBoundary (addField)
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (lap)
open APFPaper6.TwoWaysGrid (the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order)

open APFOne.RelativeRecombination (shifted secondKnock original_second_knock_executes)


open LawsOfForm (eightStep settle)
open APFMark.Inside (secondRingWire secondCellIn feedBack)

open APFOne.Quarter (LinksQ StQ stepQO actQO runsQO InClassQO)
open APFOne.FirstPairRecord (start target)
open APFSib.Links (tickSecondThrough tickThrough)

open APFOne.Quarter (turnLinksAll)
abbrev Count := ZMod 4
/-- Finite oriented walks from the original site, including retracing a step. -/
inductive Path (L : LinksQ) : V3 → Count → Prop
  | origin : Path L site 0
  | forward {p t} (k : Fin 3) : Path L p t →
      Path L (MarkGrid.ahead k p) (t + L k p)
  | backward {p t} (k : Fin 3) : Path L (MarkGrid.ahead k p) t →
      Path L p (t - L k p)

def OddLoop (L : LinksQ) := Path L site 1 ∨ Path L site 3

theorem reversePath (L : LinksQ) {q : V3} {b : Count} (h : Path L q b)
    {a : Count} (g : Path L q a) : Path L site (a-b) := by
  induction h generalizing a with
  | origin => simpa using g
  | @forward p t k _ ih =>
    have e := ih (.backward k g)
    convert e using 1
    abel
  | @backward p t k _ ih =>
    have e := ih (.forward k g)
    convert e using 1
    abel

theorem axis (L : LinksQ) (f : ℤ → V3) (k : Fin 3)
    (inc : ∀ n, MarkGrid.ahead k (f n) = f (n+1))
    (initial : ∃ a, Path L (f 0) a) (n : ℤ) : ∃ b, Path L (f n) b := by
  induction n using Int.induction_on with
  | zero => exact initial
  | succ i ih =>
    obtain ⟨a,h⟩ := ih
    rw [← inc]
    exact ⟨_,.forward k h⟩
  | pred i ih =>
    obtain ⟨a,h⟩ := ih
    refine ⟨_,Path.backward (t := a) k ?_⟩
    rw [inc,sub_add_cancel]
    exact h

theorem accessible (L : LinksQ) (p : V3) : ∃ a, Path L p a := by
  obtain ⟨x,y,z⟩ := p
  have X := axis L (fun t => ⟨t,0,0⟩) 0 (fun _ => rfl) ⟨_,.origin⟩ x
  have Y := axis L (fun t => ⟨x,t,0⟩) 1 (fun _ => rfl) X y
  exact axis L (fun t => ⟨x,y,t⟩) 2 (fun _ => rfl) Y z

theorem trivialize (L : LinksQ) (h : ¬ OddLoop L) :
    ∃ g : V3 → Count, g site = 0 ∧ RealLinks (turnLinksAll g L) := by
  choose a ha using accessible L
  refine ⟨fun p => a site - a p,sub_self _,?_⟩
  intro k p
  have both := reversePath L (ha (MarkGrid.ahead k p)) (.forward k (ha p))
  have eq : turnLinksAll (fun p => a site - a p) L k p =
      a p + L k p - a (MarkGrid.ahead k p) := by
    change L k p + (a site - a (MarkGrid.ahead k p)) - (a site - a p) = _
    ring
  rw [eq]
  generalize a p + L k p - a (MarkGrid.ahead k p) = c at both ⊢
  fin_cases c
  · exact Or.inl rfl
  · exact False.elim (h (.inl both))
  · exact Or.inr rfl
  · exact False.elim (h (.inr both))

end Seeker.Coupling
