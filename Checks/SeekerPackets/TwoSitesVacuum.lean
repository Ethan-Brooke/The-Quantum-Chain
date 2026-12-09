import TwoSitesTrio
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
open Seeker.Coupling
open Seeker.Derivation
open Seeker.Downstream APFClosedWorld.Occupant
open Seeker.RowBridge
namespace Seeker.FieldNetwork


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

open APFPaper6.TwoWaysGrid (openAt madeF openFirstAt openSecondAt madeFirstF madeSecondF)

open APFOne.Quarter (DistQ DeltaQ renameQ forgetQ RespectsQ)
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000

open APFSib.Links (iPow iTurn trueFrom iTurn_apply)
open APFPaper6.MarkWorld (relay)
open APFPaper6.TwoWays (opOn cmul)
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

def localBit (b : JField → Bool) : Prop :=
  ∃ (p q : V3) (read : TwoWays.Joint2 → Bool), ∀ F, b F = read (F p q)
def blank : JField := fun _ _ => zeroJ
def frozen (b : JField → Bool) (x y : JField) := b x = b blank ∧ b y = b blank
def distinct3 (u v w : Trio) := u ≠ v ∧ u ≠ w ∧ v ≠ w

theorem splitBit (m : Memory) (b : JField → Bool) (h : localBit b) :
    frozen b (released false m).1.2 (released true m).1.2 ∨
    frozen b (advance (released false m)).1.2 (advance (released true m)).1.2 := by
  obtain ⟨p,q,read,e⟩ := h
  by_cases r : p = site ∧ q = site
  · obtain ⟨rfl,rfl⟩ := r
    right
    simp only [frozen,e,middleBlank,blank,and_self]
  · left
    simp [frozen,e,heldField,onlyAtJ,r,blank]

theorem twoFrozen (u v w : Trio) (h : distinct3 u v w) :
    let a := u.1 = w.1 ∧ v.1 = w.1
    let b := u.2.1 = w.2.1 ∧ v.2.1 = w.2.1
    let c := u.2.2 = w.2.2 ∧ v.2.2 = w.2.2
    ¬ ((a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c)) := by
  revert h
  revert u v w
  unfold distinct3
  decide

/-- Each local bit has one fixed joint as input. Even arbitrary readouts at
three such wires cannot keep vacuum and both successes apart at both cuts. -/
theorem vacuumLower (m : Memory) (code : JField → Trio)
    (i : localBit fun F => (code F).1)
    (j : localBit fun F => (code F).2.1)
    (k : localBit fun F => (code F).2.2)
    (f : Trio → Trio) (inj : Function.Injective f) (vac : f (code blank) = code blank)
    (d : Trio → Prop) (off : ¬ d (code blank))
    (initial : ∀ a, d (code (released a m).1.2))
    (step : ∀ a, code (advance (released a m)).1.2 = f (code (released a m).1.2))
    (test : ∀ a, d (f (code (advance (released a m)).1.2)) ↔ a = false) : False := by
  have h : distinct3 (code (released false m).1.2) (code (released true m).1.2) (code blank) := by
    refine ⟨?_,fun e => off (e ▸ initial false),fun e => off (e ▸ initial true)⟩
    intro e
    have bad := (test false).mpr rfl
    rw [step,e,← step] at bad
    exact Bool.noConfusion ((test true).mp bad)
  have t : distinct3 (code (advance (released false m)).1.2)
      (code (advance (released true m)).1.2) (code blank) := by
    rw [step,step]
    exact ⟨inj.ne h.1,fun e => h.2.1 (inj (e.trans vac.symm)),
      fun e => h.2.2 (inj (e.trans vac.symm))⟩
  have u := twoFrozen _ _ _ h
  have v := twoFrozen _ _ _ t
  rcases splitBit m _ i with a|a <;> rcases splitBit m _ j with b|b <;>
    rcases splitBit m _ k with c|c
  · exact u (.inl ⟨a,b⟩)
  · exact u (.inl ⟨a,b⟩)
  · exact u (.inr (.inl ⟨a,c⟩))
  · exact v (.inr (.inr ⟨b,c⟩))
  · exact u (.inr (.inr ⟨b,c⟩))
  · exact v (.inr (.inl ⟨a,c⟩))
  · exact v (.inl ⟨a,b⟩)
  · exact v (.inl ⟨a,b⟩)

theorem fullUpper :
    (∀ u v, exchange u = exchange v ↔ u = v) ∧ exchange (sample blank) = sample blank ∧
    (sample blank).1.1 = false := by
  refine ⟨?_,rfl,rfl⟩
  intro u v
  constructor
  · intro h
    rw [← afterFour u,← afterFour v,h]
  · exact congrArg exchange

end Seeker.FieldNetwork
