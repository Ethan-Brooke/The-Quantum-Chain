import AfterNamed
import ReadAfterService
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
namespace Seeker.Return


open LawsOfForm (Expr value)
open APFMark.Inside (drawCell firstOf secondOf readsCell)
open APFOne.ReadAfterService (checkAndReturn written reads_after_full_service)

def leftD (s : St gTwo) := readD (readsCell (firstOf s.2))
def rightD (s : St gTwo) := readD (readsCell (secondOf s.2))
def both (a b : Expr) : Expr := .cross (.beside (.cross a) (.cross b))
def eqWire (a b : Expr) : Expr := .beside (both a b) (both (.cross a) (.cross b))
def leftWire := eqWire (.var 6) (.var 10)
def rightWire := eqWire (.var 15) (.var 19)
def agreeWire := eqWire leftWire rightWire
def bit (e : Expr) (s : St gTwo) := value (drawCell _ s.2 e)
def probeAt (e : Expr) := checkAndReturn site e
def checked (e : Expr) (s : St gTwo) :=
  ServingMotion.finish (written (ServingMotion.finish s) e)
def answers (C : NNReal) (s : St gTwo) (e : Expr) :=
  InClass C gTwo s ⟨gTwo,probeAt e⟩

theorem eqBit (a b : Expr) (s : St gTwo) : bit (eqWire a b) s = (bit a s == bit b s) := by
  change (!((!bit a s) || (!bit b s)) || !((!!bit a s) || (!!bit b s))) = _
  cases bit a s <;> cases bit b s <;> rfl

theorem leftRead (s : St gTwo) :
    bit leftWire (ServingMotion.finish s) = pole (leftD s) := by
  rw [leftWire,eqBit]
  rfl

theorem rightRead (s : St gTwo) :
    bit rightWire (ServingMotion.finish s) = pole (rightD s) := by
  rw [rightWire,eqBit]
  rfl

theorem readComparison (s : St gTwo) :
    bit agreeWire (ServingMotion.finish s) = true ↔ readRun (familyOf (leftD s) (rightD s)) := by
  rw [agreeWire,eqBit,leftRead,rightRead,beq_iff_eq,sideIff,exactPhase,familyPhase]

theorem onHeld (s : St gTwo)
    (l : APFPaper5.K1.SideAndRing.held (readsCell (firstOf s.2)))
    (r : APFPaper5.K1.SideAndRing.held (readsCell (secondOf s.2))) :
    bit leftWire (ServingMotion.finish s) = (readsCell (firstOf s.2)).1 ∧
    bit rightWire (ServingMotion.finish s) = (readsCell (secondOf s.2)).1 :=
  ⟨(leftRead s).trans (Contact.sideBit _ l),(rightRead s).trans (Contact.sideBit _ r)⟩

theorem paidTests (C : NNReal) (hc : 1 ≤ C) (s : St gTwo) (paid : s.1.1 (pairKey site) = true) :
    (answers C s leftWire ↔ pole (leftD s) = true) ∧
    (answers C s rightWire ↔ pole (rightD s) = true) ∧
    (answers C s agreeWire ↔ readRun (familyOf (leftD s) (rightD s))) := by
  have v (e : Expr) : answers C s e ↔ bit e (ServingMotion.finish s) = true :=
    (reads_after_full_service C hc site e s paid).2.2.1
  rw [v,v,v,leftRead,rightRead,readComparison]
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

theorem sameThree (e : Expr) : charge (probeAt e) = resource gTwo protocol.val :=
  (ReadAfterService.check_bill site e).trans bill.symm

theorem checkedData (s : St gTwo) (e : Expr) :
    (checked e s).1 = s.1 ∧ leftD (checked e s) = leftD s ∧ rightD (checked e s) = rightD s :=
  ⟨rfl,rfl,rfl⟩

end Seeker.Return
