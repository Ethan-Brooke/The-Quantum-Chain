/-
name: APFVoid_on_096_two_phases_are_held_at_one_cut_and_of_three_fixed_offers_exactly_the_one_that_fits_their_sum_runs_and_wipes_them_before_either_is_read_alone
title: On 096 two phases are held at one cut, and of three fixed offers exactly the one that fits their sum runs, and wipes them before either is read alone
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, two held rings into the 096 merge (Closet void/held-rings-into-merge-096), 23 December 2026, message 034; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is
 dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. fromLaunch, listed, noSettingFee, prepared: from the original launch, one wire sets a phase on each of two rings, at no charge and with the listed marks as they were.
 2. selected, emptySelects, guardRuns, onlyJoint: three questions, for both minus, both plus, and neither. Exactly one is allowed; the empty setting goes with the middle one.
 3. erased, enters, cost: the offer that runs leaves only its own yes or no, and then the original room and the original three keys.
 4. valueCount: the three stand for the sums minus two, nought and two.
note: The question is of the two together. So the sum is worked out by the choice of offer. The general input of oriented multiplicity is not derived. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoPhasesHeldAtOneCutOf096AndThreeOffersThatAskOfBoth
import Theorems.Thm_APFVoid_on_096_two_choices_held_at_one_cut_on_two_rings_each_send_their_own_lap_and_a_mixed_pair_is_told_from_no_pair_at_the_whole_three_keys
import Definitions.Def_APFVoid_TwoChoicesHeldOnTwoRingsOf096AndTheOfferThatFitsBoth

set_option autoImplicit false

noncomputable section

namespace Astra.HeldPortGate

open APFPaper1.Continuation APFOne LawsOfForm

open APFMark.Inside (twoModulators Wire runWire drawCell sideAt cellReads)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Interface149 (eight)

open Seeker.Frame194 (paired)

open EmissionMultiplicity (W kept)

open HeldRoute096 (phase clean)

open PortGate093 (literal flag)

private theorem wireRun (w : Wire twoModulators.dims) (s : Room) :
    Executes step (applyWire w) s (acted w s) := ⟨_,⟨trivial,rfl⟩,rfl⟩

private theorem wireFee (w : Wire twoModulators.dims) : charge (applyWire w) ⊆ keys := by
  change keptFrag _ _ _ (.marks (0,0) (.wire twoModulators w)) ∪ ∅ ⊆ keys
  rw [Finset.union_empty]; exact Seeker.Dispatch.wireCost w

-- The shared reset is before the choice of either input.

theorem fromLaunch : Executes step base EmissionMultiplicity.source initial ∧ charge base = keys := by
  have old := EmissionMultiplicity.launch 0
  exact ⟨(executes_append step _ _ _ _).mpr ⟨_,old.1,wireRun _ _⟩,
    by rw [base,charge_append,old.2,Finset.union_eq_left.mpr (wireFee _)]⟩

theorem listed (a b : Bool) (s : Room) (i : Fin 2) :
    ((acted (settingWire a b) s).2.1 i = s.2.1 i) ∧
    sideAt twoModulators.dims twoModulators.content i (acted (settingWire a b) s).2 =
      sideAt twoModulators.dims twoModulators.content i s.2 := by
  fin_cases i <;> constructor <;> rfl

theorem noSettingFee (a b : Bool) : charge (setting a b) = ∅ := by
  classical
  let w := settingWire a b
  have free : APFMark.Words.keptFrag twoModulators twoModulators twoModulators (.wire twoModulators w) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i mem
    change i ∈ (Finset.univ.filter fun j : Fin 2 => twoModulators = twoModulators ∧
      ∃ h : j.val < 2, (⟨j.val,h⟩ : Fin 2) ∈ APFMark.Inside.canChangeSide twoModulators
        (runWire twoModulators.dims w)) at mem
    obtain ⟨_,hi,room,diff⟩ := (Finset.mem_filter.mp mem).2
    exact diff (listed a b (kept.1,room) i).2
  change (APFMark.Words.keptFrag _ _ _ _).map (inrE gTwo) ∪ ∅ = ∅
  rw [free,Finset.map_empty,Finset.empty_union]

theorem prepared (a b : Bool) :
    Executes step (setting a b) initial (held a b) ∧ (held a b).1 = kept.1 ∧
    paired (held a b) (phase a,phase b) := by
  refine ⟨wireRun _ _,rfl,?_⟩
  cases a <;> cases b <;> constructor <;> apply Prod.ext
  all_goals first | rfl | (funext j; fin_cases j <;> rfl)

theorem valueCount (a b : Bool) : 2*((count a b).val:ℤ)-2 = sign a + sign b := by
  cases a <;> cases b <;> decide

private theorem gateBit (s : Room) (a b : Bool) (h : paired s (phase a,phase b)) (k : Fin 2) (j : Fin 8) :
    flag (gate k j) s = eight (phase (if k=0 then a else b)) j := by
  have raw := Seeker.Timed150.rawGate k j s
  have ph : Seeker.Domain089.context89 s.2 k = (Seeker.Interface149.input (phase (if k=0 then a else b)),
      eight (phase (if k=0 then a else b))) := by fin_cases k; exact h.1; exact h.2
  have val := raw.trans (congrFun (congrArg Prod.snd ph) j)
  fin_cases k <;> fin_cases j <;> exact val

private theorem railValue (j : Fin 8) (s : Room) :
    flag (sameRail j) s = (flag (gate 0 j) s && flag (gate 1 j) s) := by
  change (!((!(flag (gate 0 j) s)) || (!(flag (gate 1 j) s)))) = _
  cases flag (gate 0 j) s <;> cases flag (gate 1 j) s <;> rfl

theorem selected (s : Room) (a b : Bool) (h : paired s (phase a,phase b)) (k : Fin 3) :
    flag (question k) s = true ↔ k=count a b := by
  fin_cases k
  · change flag (sameRail 3) s = true ↔ _
    rw [railValue,gateBit _ _ _ h,gateBit _ _ _ h]; cases a <;> cases b <;> decide
  · change (!(flag (sameRail 3) s || flag (sameRail 7) s)) = true ↔ _
    rw [railValue,railValue,gateBit _ _ _ h,gateBit _ _ _ h,gateBit _ _ _ h,gateBit _ _ _ h]
    cases a <;> cases b <;> decide
  · change flag (sameRail 7) s = true ↔ _
    rw [railValue,gateBit _ _ _ h,gateBit _ _ _ h]; cases a <;> cases b <;> decide

theorem emptySelects (k : Fin 3) : flag (question k) initial = true ↔ k=1 := by
  fin_cases k <;> decide +kernel

theorem guardRuns (s : Room) (k : Fin 3) (t : Room) :
    Executes step (guardWord k) s t ↔ flag (question k) s=true ∧ t=screened k s := by
  constructor
  · rintro ⟨_,⟨_,rfl⟩,_,⟨hit,rfl⟩,rfl⟩; exact ⟨hit,rfl⟩
  · rintro ⟨hit,rfl⟩; exact ⟨_,⟨trivial,rfl⟩,_,⟨hit,rfl⟩,rfl⟩

theorem onlyJoint (a b : Bool) (k : Fin 3) (t : Room) :
    Executes step (guardWord k) (held a b) t ↔ k=count a b ∧ t=screened k (held a b) := by
  rw [← selected _ _ _ (prepared a b).2.2]
  constructor
  · rintro ⟨_,⟨_,rfl⟩,_,⟨hit,rfl⟩,rfl⟩; exact ⟨hit,rfl⟩
  · rintro ⟨hit,rfl⟩; exact ⟨_,⟨trivial,rfl⟩,_,⟨hit,rfl⟩,rfl⟩

theorem erased (k : Fin 3) (s : Room) :
    (∀ j, (screened k s).2.2 j = Form.blank) ∧
    ∀ i, value ((screened k s).2.1 i) = flag (question k) s := ⟨fun _ => rfl,fun _ => rfl⟩

theorem enters (a b : Bool) (k : Fin 3) :
    Executes step (before a b k) EmissionMultiplicity.source kept ↔ k=count a b := by
  constructor
  · intro ex
    obtain ⟨_,pre,_⟩ := (executes_append step _ _ _ _).mp ex
    obtain ⟨z,pr,g⟩ := (executes_append step _ _ _ _).mp pre
    have preparedHere := (executes_append step _ _ _ _).mpr ⟨_,fromLaunch.1,(prepared a b).1⟩
    rw [(Seeker.Pair083.reached83 _ pr).symm.trans (Seeker.Pair083.reached83 _ preparedHere)] at g
    exact ((onlyJoint _ _ _ _).mp g).1
  · intro yes
    have g := (onlyJoint a b k _).mpr ⟨yes,rfl⟩
    exact (executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr
      ⟨_,(executes_append step _ _ _ _).mpr ⟨_,fromLaunch.1,(prepared a b).1⟩,g⟩,
      HeldRoute096.cleanRun _⟩

theorem cost (a b : Bool) (k : Fin 3) : charge (before a b k) = keys := by
  have G : charge (guardWord k) ⊆ keys := by
    change keptFrag _ _ _ (.marks (0,0) (.wire twoModulators (guardWire k))) ∪
        ((∅ : Finset (Fin 2)).map (inrE gTwo) ∪ ∅) ⊆ keys
    rw [Finset.union_empty]
    apply Finset.union_subset (Seeker.Dispatch.wireCost _)
    intro v h
    obtain ⟨i,hi,_⟩ := Finset.mem_map.mp h
    exact (Finset.notMem_empty i hi).elim
  have H : charge clean ⊆ keys := wireFee _
  rw [before,charge_append,charge_append,charge_append,fromLaunch.2,noSettingFee,
    Finset.union_empty,Finset.union_eq_left.mpr G,Finset.union_eq_left.mpr H]

end Astra.HeldPortGate
