/-
name: APFVoid_the_two_opposed_outcomes_are_left_open_and_no_others_exactly_by_the_pairs_own_record_and_a_word_can_leave_them_so_without_paying_for_that_record
title: The two opposed outcomes are left open and no others exactly by the pair's own record, and a word can leave them so without paying for that record
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. recordsOfPreparation, originalPreparation: from a pair with every outcome open, a run of makings leaves just one opposed pair of outcomes exactly when it is that pair's record and nothing else.
 2. occupiedField, occupiedSupport, recordedRequest: the occupant's own place is such, and asking for the pair needs that one record, at one unit.
 3. inheritedRelation: two requests for the modulators leave the opposed outcomes as they are and do not keep the pair's record on their own bill.
note: So a relation can be there and not be paid for by the word at hand. It is the original room's pair, and not P10's joint of two occupants. The room is the original one of 097 or 316, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ThePairsOwnRecordAtTheOccupiedPlace
import Theorems.Thm_APFVoid_on_the_original_family_K1s_table_is_the_saving_when_two_requests_are_served_in_a_row_and_it_can_be_read_from_which_trials_still_fit
import Definitions.Def_APFVoid_TwoRequestsServedInARowAndWhatIsSaved

set_option autoImplicit false

namespace Astra.RelationAtK1

open APFPaper1.Continuation APFPaper6 APFPaper6.TiedGrid APFOne

open APFOne.TicksBeforePair (site)

open Astra.FamilyNecessity310 (Index key needs serves keeper)

open Astra.JointRequestK1 (request serial readPrice table)

open APFOne.OccupiedFlight (charge)

private theorem onlyRecord (u : Bool) (r : RecHere)
    (h : ∀ x, allowsHere (.inr u) x → allowsHere r x) : r = .inr u := by
  have a := h (false,false)
  have b := h (false,true)
  have c := h (true,false)
  have d := h (true,true)
  rcases r with ⟨w,s⟩ | v
  · cases w <;> cases s <;> cases u <;> simp_all [allowsHere]
  · cases v <;> cases u <;> simp_all [allowsHere]

/-- Exact two-pair support after any list of makings at the same present marks.
    Each possible value of either individual side is retained in the test. -/
theorem recordsOfPreparation (J : TwoWays.Joint2) (full : ∀ x, canBe J x)
    (L : List RecHere) (u : Bool) :
    (∀ x, canBe (L.foldr gainRec J) x ↔ allowsHere (.inr u) x) ↔
      L.toFinset = {.inr u} := by
  have bridge := what_can_be_found_after_makings_is_what_the_records_made_allow J full L
  constructor
  · intro profile
    have supported (r : RecHere) (hr : r ∈ L.toFinset) : r = .inr u :=
      onlyRecord u r fun x hx => (bridge x).mp ((profile x).mpr hx) r hr
    have present : Sum.inr u ∈ L.toFinset := by
      by_contra missing
      have all := (profile (true,!u)).mp ((bridge _).mpr
        (fun r hr => False.elim (missing (supported r hr ▸ hr))))
      cases u <;> simp [allowsHere] at all
    ext r
    exact ⟨fun hr => Finset.mem_singleton.mpr (supported r hr),
      fun hr => (Finset.mem_singleton.mp hr) ▸ present⟩
  · intro records x
    rw [bridge, records]
    change (∀ r ∈ ({Sum.inr u} : Finset RecHere), allowsHere r x) ↔ _
    simp

/-- The paper's fully open starting pair witnesses the nonvacuous preparation problem. -/
theorem originalPreparation (L : List RecHere) (u : Bool) :
    (∀ x, canBe (L.foldr gainRec (TwoWays.pairOf ⟨1,0,1,0⟩ ⟨-1,0,1,0⟩)) x ↔
      allowsHere (.inr u) x) ↔ L.toFinset = {.inr u} :=
  recordsOfPreparation _ every_pair_of_sides_can_be_found_on_the_starting_pair L u

/-- The two-modulator occupant has the original grid joint used by the sequential test. -/
theorem occupiedField : (occTwo site).1.2 site site = ByTheTie.jointAtTheTie site := rfl

theorem occupiedSupport (x : Bool × Bool) :
    canBe ((occTwo site).1.2 site site) x ↔ allowsHere (.inr false) x := by
  obtain ⟨a,b⟩ := x
  let v : ByTheTie.Two := ![a,b]
  have support := ByTheTie.found_in_turn_at_the_tie_iff site v
  have h : canBe ((occTwo site).1.2 site site) (a,b) ↔ b = !a := by
    refine Iff.trans ?_ support
    constructor
    · intro h r _
      cases r
      exact h
    · intro h
      exact h () (Finset.mem_singleton_self _)
  rw [h]
  cases a <;> cases b <;> simp [allowsHere]

/-- Coordinate zero requests the booked opposed-pair distinction. -/
theorem recordedRequest (ε : ℝ) :
    FamilyNecessity310.distinction 0 = dGridTwo site ∧ key 0 = pairKey ∧
    needs {0} = {pairKey} ∧
    serves (keeper {0}) {0} ∧
    APFOne.calibration gTwo (APFOne.resource gTwo (keeper {0}).val) = 1 ∧
    (∀ q : Pr gTwo, serves q {0} → 1 ≤ APFOne.calibration gTwo (APFOne.resource gTwo q.val)) ∧
    readPrice ε (request {0}) = ε ∧ table ε 0 0 = ε := by
  obtain ⟨service, price, lower⟩ := FamilyNecessity310.minimum_bill ({0} : Finset Index)
  have key0 : key 0 = pairKey := rfl
  refine ⟨rfl,key0,?_,service,by simpa using price,by simpa using lower,?_,?_⟩
  · rw [FamilyNecessity310.necessity]
    simp [key0]
  · rw [JointRequestK1.readRequest,JointRequestK1.price]
    have ledger := FamilyNecessity310.keeper_records ({0} : Finset Index)
    rw [JointRequestK1.originalWord] at ledger
    change charge (request {0}) = _ at ledger
    simp [ledger]
  · simp [JointRequestK1.tableEntry]

/-- Both modulator requests execute and leave the full opposed two-pair support in
    place. Their own whole history pays for the two named modulator keys only. -/
theorem inheritedRelation :
    (∃ z, Executes APFOne.step (serial {1} {2}) (occTwo site) z ∧
      z.1 = (occTwo site).1 ∧
      ∀ x, canBe (z.1.2 site site) x ↔ allowsHere (.inr false) x) ∧
    Fixed097.fits (serial {1} {2}) ∧
    charge (serial {1} {2}) = {key 1, key 2} ∧ pairKey ∉ charge (serial {1} {2}) := by
  obtain ⟨⟨z,run,grid⟩,fits,bill⟩ := JointRequestK1.paidSerial {1} {2}
  refine ⟨⟨z,run,grid,fun x => by rw [grid]; exact occupiedSupport x⟩,fits,?_,?_⟩
  · rw [bill]
    simp
  · rw [bill]
    change key 0 ∉ (({1} : Finset Index) ∪ {2}).image key
    simp [FamilyNecessity310.key_injective.eq_iff]

end Astra.RelationAtK1
