/-
name: APFVoid_On_096_each_of_two_banks_can_be_absent_or_minus_or_plus_and_of_five_fixed_offers_exactly_the_one_that_fits_their_total_runs_with_no_record_of_either
title: On 096 each of two banks can be absent or minus or plus, and of five fixed offers exactly the one that fits their total runs, with no record of either
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 035, one ring calibrates the two-ring sum (Closet void/one-ring-unit-096), 23 December 2026, 13:17; research, carried under record 196. Definitions are placed apart from theorems, and raised limits are taken out. No statement
 is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. original, blank, listed, setup: nine preparations from one launch, at three units.
 2. erased, matching, entryIff, entryFee: the offers ask of both at once, and wipe them.
note: The offer is chosen by a question of the two together. P10 is not derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. The general input of oriented multiplicity is not derived. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_NinePreparationsOfTwoBanksAndFiveOffersThatAskOfBoth
import Theorems.Thm_APFVoid_what_the_two_held_signs_bring_to_the_inlet_of_096_is_no_sum_of_a_part_for_each_and_no_one_word_can_carry_their_sum_from_these_cuts
import Definitions.Def_APFVoid_TheInletOf096ForEachPairOfHeldSigns

set_option autoImplicit false

noncomputable section

namespace Astra.UnitSeats096

open APFPaper1.Continuation APFOne LawsOfForm

open APFMark.Inside (twoModulators Wire runWire sideAt)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Interface149 (eight)

open EmissionMultiplicity (W kept source)

open HeldPortGate (initial base acted applyWire)

open PortGate093 (flag literal)

theorem original (a b : Bool) :
    held (if a then 2 else 0) (if b then 2 else 0) = HeldPortGate.held a b := by
  cases a <;> cases b <;> apply Prod.ext <;> first | rfl | (apply Prod.ext <;> funext j <;> fin_cases j <;> rfl)

theorem blank : held 1 1 = initial := by
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> funext j <;> fin_cases j <;> rfl

theorem listed (a b : Seat) (s : Room) (i : Fin 2) :
    (acted (wire a b) s).2.1 i = s.2.1 i ∧
    sideAt twoModulators.dims twoModulators.content i (acted (wire a b) s).2 =
      sideAt twoModulators.dims twoModulators.content i s.2 := by
  fin_cases i <;> constructor <;> rfl

private theorem emptyFee (a b : Seat) : charge (applyWire (wire a b)) = ∅ := by
  classical
  have free : APFMark.Words.keptFrag twoModulators twoModulators twoModulators (.wire twoModulators (wire a b)) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i mem
    change i ∈ (Finset.univ.filter fun j : Fin 2 => twoModulators = twoModulators ∧
      ∃ h : j.val < 2, (⟨j.val,h⟩ : Fin 2) ∈ APFMark.Inside.canChangeSide twoModulators
        (runWire twoModulators.dims (wire a b))) at mem
    obtain ⟨_,hi,room,diff⟩ := (Finset.mem_filter.mp mem).2
    exact diff (listed a b (kept.1,room) i).2
  change (APFMark.Words.keptFrag _ _ _ _).map (inrE gTwo) ∪ ∅ = ∅
  rw [free,Finset.map_empty,Finset.empty_union]

theorem setup (a b : Seat) : Executes step (before a b) source (held a b) ∧ charge (before a b)=keys := by
  have one : Executes step (setting a b) initial (held a b) ∧ charge (setting a b)=∅ := by
    unfold setting; split
    · rename_i h; obtain ⟨rfl,rfl⟩ := h; rw [blank]; exact ⟨rfl,rfl⟩
    · exact ⟨⟨_,⟨trivial,rfl⟩,rfl⟩,emptyFee _ _⟩
  exact ⟨(executes_append step _ _ _ _).mpr ⟨_,HeldPortGate.fromLaunch.1,one.1⟩,
    by rw [before,charge_append,HeldPortGate.fromLaunch.2,one.2,Finset.union_empty]⟩

theorem erased (s : Room) (k : Fin 5) : (∀ j,(acted (checkWire k) s).2.2 j=Form.blank) ∧
    ∀ i,value ((acted (checkWire k) s).2.1 i) = flag (question k) s := ⟨fun _ => rfl,fun _ => rfl⟩

theorem matching (a b : Seat) (k : Fin 5) : flag (question k) (held a b)=true ↔ k=index a b := by
  fin_cases a <;> fin_cases b <;> fin_cases k <;> decide +kernel

private theorem screenRuns (s : Room) (k : Fin 5) (t : Room) :
    Executes step (screen k) s t ↔ flag (question k) s=true ∧ t=acted (checkWire k) s := by
  constructor
  · rintro ⟨_,⟨_,rfl⟩,_,⟨hit,rfl⟩,rfl⟩; exact ⟨hit,rfl⟩
  · rintro ⟨hit,rfl⟩; exact ⟨_,⟨trivial,rfl⟩,_,⟨hit,rfl⟩,rfl⟩

theorem entryIff (a b : Seat) (k : Fin 5) (t : Room) :
    Executes step (entry a b k) source t ↔ k=index a b ∧ t=kept := by
  have pos (yes : k=index a b) : Executes step (entry a b k) source kept :=
    (executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr ⟨_,(setup a b).1,
      (screenRuns _ _ _).mpr ⟨(matching _ _ _).mpr yes,rfl⟩⟩,HeldRoute096.cleanRun _⟩
  constructor
  · intro go
    obtain ⟨_,pr,_⟩ := (executes_append step _ _ _ _).mp go
    obtain ⟨v,pre,sc⟩ := (executes_append step _ _ _ _).mp pr
    have eq := (Seeker.Pair083.reached83 _ pre).symm.trans (Seeker.Pair083.reached83 _ (setup a b).1)
    rw [eq] at sc
    have yes := (matching _ _ _).mp ((screenRuns _ _ _).mp sc).1
    exact ⟨yes,(Seeker.Pair083.reached83 _ go).symm.trans (Seeker.Pair083.reached83 _ (pos yes))⟩
  · rintro ⟨yes,rfl⟩; exact pos yes

theorem entryFee (a b : Seat) (k : Fin 5) : charge (entry a b k)=keys := by
  have G : charge (screen k) ⊆ keys := by
    change keptFrag _ _ _ (.marks (0,0) (.wire twoModulators (checkWire k))) ∪
        ((∅ : Finset (Fin 2)).map (inrE gTwo) ∪ ∅) ⊆ keys
    rw [Finset.union_empty]
    apply Finset.union_subset (Seeker.Dispatch.wireCost _)
    intro v h
    obtain ⟨i,hi,_⟩ := Finset.mem_map.mp h
    exact (Finset.notMem_empty i hi).elim
  have H : charge HeldRoute096.clean ⊆ keys := by
    change keptFrag _ _ _ (.marks (0,0) (.wire twoModulators _)) ∪ ∅ ⊆ keys
    rw [Finset.union_empty]; exact Seeker.Dispatch.wireCost _
  rw [entry,charge_append,charge_append,(setup a b).2,Finset.union_eq_left.mpr G,Finset.union_eq_left.mpr H]

end Astra.UnitSeats096
