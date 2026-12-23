/-
name: APFVoid_on_096_one_opposite_pair_of_routes_is_removed_from_a_completed_reading_with_the_same_room_the_same_bill_and_the_same_paid_futures
title: On 096 one opposite pair of routes is removed from a completed reading, with the same room, the same bill and the same paid futures
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/multiplicity_096 and opposite_deletion, 22 December 2026, on his yes of 09:46 to MSG builder 615; research,
 carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. onlyThree: at the chosen heading just three routes arrive, giving +4i, +4i and -4i. Repeating a selection already paid for keeps the first alone.
 2. bothPaid, deletionAtCompletedCut: both preparations finish at seven addresses, in the same whole room, and every paid continuation agrees.
 3. separateRoutesPaid: the three routes each run alone, at eight, nine and nine addresses.
 4. earlierSeparator: before the shared terminal word another test at seven addresses tells the two fields apart.
note: Void: the pair is removed among the arrivals at one heading. The deletion of independently supplied members stays open. The launch is on the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. The flat relay is supplied. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheThreeRoutesOf096TheirFilterAndTheWordsOfTheTwoPreparations
import Theorems.Thm_APFVoid_one_launch_of_096_gives_every_net_count_by_waiting_two_selections_split_it_on_both_sides_and_one_shared_step_makes_two_histories_one
import Definitions.Def_APFVoid_TheLapsAfterTheServiceOf096TheirFieldsTheTerminalWordAndTheTwoSelections

set_option autoImplicit false

namespace Astra.OppositeDeletion096
noncomputable section

open APFPaper6 APFPaper6.TurnRule3 APFPaper1.Continuation APFOne

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Lineage091 (lapRuns91 move91 flightWord91)

open Astra.EmissionMultiplicity

private theorem throughMask (s : Room) (q : V3) (b : Bool) :
    upperRow (act (.grid _ (.mk (0,0) false q b)) s) = mask q b (upperRow s) := by
  funext p
  change (TwoWaysGrid.madeSecondF q b s.1.2 site p).1 = _
  by_cases e : p=q <;> simp [TwoWaysGrid.madeSecondF,TwoWays.gainSecond,mask,e,TwoWaysGrid.zeroJ,nil4,upperRow]

private theorem toPulse (q : V3) (b : Bool) (f : Row) (v : Num4)
    (h : MarkWorld.partOn b (f q) = v) : mask q b f = pulse q v := by
  funext p; by_cases e : p=q <;> simp [mask,pulse,e,h]

private theorem firstPulse : upperRow (armState false 0) = pulse returnSite ⟨4,0,0,0⟩ := by
  change upperRow (act (.grid _ (.mk (0,0) false returnSite true)) (state 1)) = _
  rw [throughMask]; apply toPulse
  have f : front (upperRow (state 1) returnSite) = 4 := by
    simpa [upperRow,returnSite,imbalance,ways] using physicalCount 0 0
  have equalParts {a b : Num4} (h : front a = front b) :
      MarkWorld.partOn true a = MarkWorld.partOn true b := by
    have r := congrArg Complex.re h
    have x := congrArg Complex.im h
    simp [front] at r x
    simp [MarkWorld.partOn,r,x]
  change MarkWorld.partOn true _ = MarkWorld.partOn true (⟨4,0,0,0⟩ : Num4)
  apply equalParts
  exact f.trans (by apply Complex.ext <;> norm_num [front])

private theorem launchValue : upperRow flying startSite = ⟨0,0,0,-4⟩ := by
  change lap (lap (upperRow (armState false 0))) startSite = _
  rw [firstPulse]; decide +kernel

private theorem packetRow : upperRow packet = pulse startSite ⟨0,0,0,-4⟩ := by
  unfold packet selectBack
  rw [throughMask]; apply toPulse
  rw [launchValue]; rfl

private theorem middleRow : upperRow middle = midRow := by
  change lap (lap (upperRow packet)) = _
  rw [packetRow]; rfl

theorem nativeValues :
    upperRow middle returnSite = ⟨4,0,0,0⟩ ∧ upperRow middle otherMid = nil4 ∧
    upperRow full meeting = ⟨0,4,0,0⟩ ∧ upperRow reduced meeting = ⟨0,4,0,0⟩ ∧
    upperRow full remote = ⟨-8,0,0,-12⟩ ∧ upperRow reduced remote = nil4 := by
  change upperRow middle _ = _ ∧ upperRow middle _ = _ ∧ lap (upperRow middle) _ = _ ∧
    lap (upperRow (act (.grid _ (.mk (0,0) false returnSite true)) middle)) _ = _ ∧
    lap (upperRow middle) _ = _ ∧ lap (upperRow (act (.grid _ (.mk (0,0) false returnSite true)) middle)) _ = _
  rw [throughMask,middleRow]
  decide +kernel

private theorem backRuns : runs selectBack flying := by
  refine ⟨site,Or.inl (Or.inr ?_)⟩
  change (upperRow flying startSite).z ≠ 0
  rw [launchValue]; decide

private theorem midRuns : runs (probe returnSite) middle := by
  refine ⟨site,Or.inl (Or.inl ?_)⟩
  change (upperRow middle returnSite).r ≠ 0
  rw [nativeValues.1]; decide

private theorem reached : Executes step middleWord source middle := by
  apply (executes_append step _ _ _ _).mpr
  refine ⟨move91 packet,?_,(lapRuns91 _ _).1.mpr rfl⟩
  apply (executes_append step _ _ _ _).mpr
  refine ⟨packet,?_,(lapRuns91 _ _).1.mpr rfl⟩
  exact (executes_append step _ _ _ _).mpr ⟨_,branchReached false 2,_,⟨backRuns,rfl⟩,rfl⟩

theorem bothReached : Executes step fullWord source full ∧ Executes step reducedWord source reduced := by
  refine ⟨(executes_append step _ _ _ _).mpr ⟨_,reached,(lapRuns91 _ _).1.mpr rfl⟩,
    (executes_append step _ _ _ _).mpr ⟨_,?_,(lapRuns91 _ _).1.mpr rfl⟩⟩
  exact (executes_append step _ _ _ _).mpr ⟨_,reached,_,⟨midRuns,rfl⟩,rfl⟩

private theorem flightFree : charge flightWord91 = ∅ := (lapRuns91 flying flying).2

private theorem oldKeys : charge flyingWord = insert midKey keys := by
  rw [flyingWord,armRun,charge_append,charge_append,(launch 1).2]
  simp only [run,charge_append,flightFree,Finset.union_empty]
  change (keys ∪ ({midKey} ∪ ∅)) ∪ ∅ = _
  simp

theorem sameCharges : charge fullWord = baseKeys ∧ charge reducedWord = baseKeys := by
  have m : charge middleWord = baseKeys := by
    simp only [middleWord,charge_append,flightFree,Finset.union_empty,oldKeys]
    change insert midKey keys ∪ ({backKey} ∪ ∅) = _
    ext r; simp [baseKeys]
  constructor
  · simp [fullWord,charge_append,m,flightFree]
  · simp only [reducedWord,charge_append,m,flightFree,Finset.union_empty]
    change baseKeys ∪ ({midKey} ∪ ∅) = _
    ext r; simp [baseKeys]; tauto

private theorem sameBook : full.1.1 = reduced.1.1 := by
  let key := TiedGrid.wayRec false (0,0) returnSite true
  have yes : middle.1.1 key = true := by
    change Function.update (Function.update (state 1).1.1 key true)
      (TiedGrid.wayRec false (0,0) startSite false) true key = true
    have ne : key ≠ TiedGrid.wayRec false (0,0) startSite false := by decide +kernel
    simp [ne]
  change middle.1.1 = Function.update middle.1.1 key true
  funext a; by_cases eq : a=key <;> simp [eq,yes]

private theorem atMeeting : front (upperRow full meeting) = front (upperRow reduced meeting) :=
  congrArg front (nativeValues.2.2.1.trans nativeValues.2.2.2.1.symm)

theorem deletionAtCompletedCut {g : Ctx} (u : Word Fr gTwo g) (C : NNReal) :
    selectedRoom meeting full = selectedRoom meeting reduced ∧
    (InClass C gTwo source ⟨g,(fullWord.append (terminalWord meeting)).append u⟩ ↔
     InClass C gTwo source ⟨g,(reducedWord.append (terminalWord meeting)).append u⟩) := by
  exact ⟨(sameSelectedRoom meeting full reduced sameBook rfl).mpr atMeeting,
    everyPaidSuffix _ _ _ _ _ bothReached.1 bothReached.2
      (sameCharges.1.trans sameCharges.2.symm) sameBook rfl atMeeting⟩

private theorem billed (w : W) (q : V3) (h : charge w = baseKeys) :
    charge (w.append (terminalWord q)) =
      baseKeys ∪ {address true site true, address false q true} := by
  rw [charge_append,h]
  rfl

private theorem seven (w : W) (q : V3) (h : charge w = baseKeys) (test : q=meeting ∨ q=remote) :
    (charge (w.append (terminalWord q))).card = 7 := by
  rw [billed _ _ h]
  unfold baseKeys
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  rcases test with rfl | rfl <;> decide +kernel

private theorem firstAndSecond (s : Room) (q : V3)
    (upper : (upperRow s q).r ≠ 0 ∨ (upperRow s q).x ≠ 0) :
    Executes step (terminalWord q) s (selectedRoom q s) := by
  have row : runs selectRow s := by
    refine ⟨q,?_⟩
    change upperRow s q ≠ ⟨0,0,0,0⟩
    intro e; rw [e] at upper; simp at upper
  have col : runs (probe q) (act selectRow s) := by
    refine ⟨site,Or.inl ?_⟩
    change MarkWorld.SideOpen true ((TwoWaysGrid.madeFirstF site true s.1.2 site q).1)
    simpa [TwoWaysGrid.madeFirstF,TwoWays.gainFirst,MarkWorld.SideOpen,upperRow] using upper
  exact ⟨_,⟨row,rfl⟩,_,⟨col,rfl⟩,rfl⟩

private theorem paid (w : W) (s : Room) (q : V3) (hw : Executes step w source s)
    (keysEq : charge w = baseKeys) (test : q=meeting ∨ q=remote)
    (upper : (upperRow s q).r ≠ 0 ∨ (upperRow s q).x ≠ 0) :
    InClass 5 gTwo source ⟨gTwo,w.append (terminalWord q)⟩ := by
  refine ⟨⟨_,(executes_append step _ _ _ _).mpr ⟨_,hw,firstAndSecond s q upper⟩⟩,?_⟩
  change ((charge _).card : NNReal) ≤ 5 + ((1+1 : ℕ) : NNReal)
  rw [seven _ _ keysEq test]; norm_num

theorem bothPaid :
    InClass 5 gTwo source ⟨gTwo,fullWord.append (terminalWord meeting)⟩ ∧
    InClass 5 gTwo source ⟨gTwo,reducedWord.append (terminalWord meeting)⟩ ∧
    (charge (fullWord.append (terminalWord meeting))).card = 7 ∧
    (charge (reducedWord.append (terminalWord meeting))).card = 7 := by
  refine ⟨paid _ _ _ bothReached.1 sameCharges.1 (Or.inl rfl) ?_,
    paid _ _ _ bothReached.2 sameCharges.2 (Or.inl rfl) ?_,
    seven _ _ sameCharges.1 (Or.inl rfl),seven _ _ sameCharges.2 (Or.inl rfl)⟩
  · rw [nativeValues.2.2.1]; decide
  · rw [nativeValues.2.2.2.1]; decide

private theorem disabled (s : Room) (q : V3) (z : upperRow s q = nil4) :
    ¬ runs (probe q) (act selectRow s) := by
  rintro ⟨p,visible⟩
  change TwoWays.secondOpen true (TwoWaysGrid.madeFirstF site true s.1.2 p q) at visible
  have e : (s.1.2 site q).1 = nil4 := z
  by_cases eq : p=site <;> simp [TwoWaysGrid.madeFirstF,eq,TwoWays.gainFirst,TwoWays.secondOpen,
    MarkWorld.SideOpen,TwoWaysGrid.zeroJ,e,nil4] at visible

theorem earlierSeparator :
    InClass 5 gTwo source ⟨gTwo,fullWord.append (terminalWord remote)⟩ ∧
    ∀ C, ¬ InClass C gTwo source ⟨gTwo,reducedWord.append (terminalWord remote)⟩ := by
  refine ⟨paid _ _ _ bothReached.1 sameCharges.1 (Or.inr rfl) ?_,?_⟩
  · rw [nativeValues.2.2.2.2.1]; decide
  · rintro C ⟨⟨z,r⟩,_⟩
    obtain ⟨a,pre,sel⟩ := (executes_append step _ _ _ _).mp r
    have eq := (Seeker.Pair083.reached83 _ pre).symm.trans (Seeker.Pair083.reached83 _ bothReached.2)
    subst a
    obtain ⟨_,⟨_,rfl⟩,_,⟨openAt,_⟩,_⟩ := sel
    exact disabled _ _ nativeValues.2.2.2.2.2 openAt

/-- Exhaust the native spatial routes, independently of their amplitudes. -/
theorem onlyThree : ∀ x y z : Triple, finish x y z = meeting ↔
    x=straight ∧ z=straight ∧ (y=survivor ∨ y=plusRoute ∨ y=minusRoute) := by
  unfold Triple
  simp only [Prod.forall]
  decide +kernel

theorem whichPass : halfway straight survivor straight = returnSite ∧
    halfway straight plusRoute straight = otherMid ∧ halfway straight minusRoute straight = otherMid ∧
    otherMid ≠ returnSite := by decide +kernel

theorem routeValues : routeWeight survivor = ⟨0,4,0,0⟩ ∧
    routeWeight plusRoute = ⟨0,4,0,0⟩ ∧ routeWeight minusRoute = ⟨0,-4,0,0⟩ := by decide +kernel

/-- The raw tick agrees with the survivors of the spatial selection. -/
theorem identicalRemainder :
    front (upperRow full meeting) =
      front (routeWeight survivor) + (front (routeWeight plusRoute) + front (routeWeight minusRoute)) ∧
    front (routeWeight plusRoute) + front (routeWeight minusRoute) = 0 ∧
    front (upperRow reduced meeting) = front (routeWeight survivor) ∧
    front (routeWeight survivor) ≠ 0 := by
  rw [nativeValues.2.2.1,nativeValues.2.2.2.1,routeValues.1,routeValues.2.1,routeValues.2.2]
  simp [front,Complex.ext_iff]

/-- Individually selecting each route reproduces its native amplitude. -/
theorem isolatedValues (p : Triple) (path : p=survivor ∨ p=plusRoute ∨ p=minusRoute) :
    upperRow (isolated p) meeting = routeWeight p ∧
      upperRow (move91 packet) (firstStop p.1) ≠ nil4 ∧
      MarkWorld.partOn true (upperRow (move91 packet) (firstStop p.1)) ≠ nil4 ∧
      MarkWorld.partOn true (upperRow (move91 (atFirst p)) (secondStop p)) ≠ nil4 := by
  have r : upperRow (atFirst p) = mask (firstStop p.1) true (lap (upperRow packet)) :=
    throughMask _ _ _
  have z : upperRow (atSecond p) = mask (secondStop p) true (lap (upperRow (atFirst p))) :=
    throughMask _ _ _
  change lap (upperRow (atSecond p)) meeting = _ ∧ lap (upperRow packet) _ ≠ _ ∧
    MarkWorld.partOn true (lap (upperRow packet) _) ≠ _ ∧
    MarkWorld.partOn true (lap (upperRow (atFirst p)) _) ≠ _
  rw [z,r,packetRow]
  rcases path with rfl | rfl | rfl <;> decide +kernel

private theorem runsFront (s : Room) (q : V3)
    (e : MarkWorld.partOn true (upperRow s q) ≠ nil4) : runs (probe q) s := by
  refine ⟨site,Or.inl ?_⟩
  change (upperRow s q).r ≠ 0 ∨ (upperRow s q).x ≠ 0
  by_contra! h
  exact e (by simp [MarkWorld.partOn,nil4,h.1,h.2])

private theorem extend {w : W} {x s : Room} {f : Fr gTwo gTwo}
    (e : Executes step w x s) (live : runs f s) :
    Executes step (w.append (.single f)) x (act f s) :=
  (executes_append step _ _ _ _).mpr ⟨_,e,_,⟨live,rfl⟩,rfl⟩

private theorem fly {w : W} {x s : Room} (e : Executes step w x s) :
    Executes step (w.append flightWord91) x (move91 s) :=
  (executes_append step _ _ _ _).mpr ⟨_,e,(lapRuns91 _ _).1.mpr rfl⟩

theorem separateRoutesPaid (p : Triple) (path : p=survivor ∨ p=plusRoute ∨ p=minusRoute) :
    InClass 7 gTwo source ⟨gTwo,(isolatedWord p).append (terminalWord meeting)⟩ ∧
    (charge ((isolatedWord p).append (terminalWord meeting))).card =
      if p = survivor then 8 else 9 := by
  have vals := isolatedValues p path
  have start : Executes step baseWord source packet := extend (branchReached false 2) backRuns
  have run1 : Executes step (isolatedWord p) source (isolated p) := fly
    (extend (fly (extend (fly start) (runsFront _ _ vals.2.2.1))) (runsFront _ _ vals.2.2.2))
  have live : (upperRow (isolated p) meeting).r ≠ 0 ∨ (upperRow (isolated p) meeting).x ≠ 0 := by
    rw [vals.1]; rcases path with rfl | rfl | rfl <;> decide +kernel
  have fee : (charge ((isolatedWord p).append (terminalWord meeting))).card =
      if p = survivor then 8 else 9 := by
    simp only [isolatedWord,baseWord,charge_append,flightFree,Finset.union_empty,oldKeys]
    rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    rcases path with rfl | rfl | rfl <;> decide +kernel
  refine ⟨⟨⟨_,(executes_append step _ _ _ _).mpr ⟨_,run1,firstAndSecond _ _ live⟩⟩,?_⟩,fee⟩
  change ((charge _).card : NNReal) ≤ 7 + ((1+1 : ℕ) : NNReal)
  rw [fee]; split <;> norm_num

end

end Astra.OppositeDeletion096
