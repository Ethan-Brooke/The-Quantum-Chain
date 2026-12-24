/-
name: APFVoid_On_096_two_single_partners_read_the_two_signed_gate_totals_of_a_left_family_and_against_every_partner_the_signal_tells_no_more_than_those_two
title: On 096 two single partners read the two signed gate totals of a left family, and against every partner the signal tells no more than those two
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 054, what the 096 reference can still tell once two families are one form (Closet void/forms-096), 23 December 2026, 21:15. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 column, two, several, any, actual.
note: That the reference must go by the merged form is not derived, and oriented multiplicity is not taken of any record. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheSignedTotalOfALeftFamilyAtOneGate
import Theorems.Thm_APFVoid_With_the_two_gates_of_096_drawn_as_readings_of_one_ring_an_opposite_pair_and_nothing_are_one_form_by_the_comparison_of_merged_families_and_the_raw_rows_are_not
import Theorems.Thm_APFVoid_At_four_epsilon_one_diagonal_probe_on_096_tells_the_farther_of_two_references_and_nothing_and_an_opposite_pair_pass_all_alike_just_when_a_vacancy_advances_once
import Definitions.Def_APFVoid_TheTwoGateOutputsOfAPhaseOn096AsAReadingOfOneRing
import Definitions.Def_APFVoid_AProbeOnTheDiagonalThatOneWordPaysForAndAnotherCannotMake

set_option autoImplicit false

noncomputable section

namespace Astra.Partner054

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W kept)

open Divide047 (point)

open JointReading096 (Family grid finalRoom measured unit)

open JointFlight096 (Slot laps)

open LiveRounds096 (three four)

open NativeGuard096 (data)

open TwoInputs096 (Phase Pair lamp)

open Banks096 (onBoth held)

open SameStop096 (Ends)

open APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFSib.K1Experiments

open APFSib.K2Readout APFSib.K1OnNRings APFSib.K1FromTheTable

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

open APFBuilder.Derived661 APFBuilder.Derived662

open APFOccupant.RingWords APFOccupant.RingWordsSpread

open APFBuilder.FamiliesAsForms LawsOfForm

open Width053 (ref sig ends)

open Exchange053 (word)

open Line096 (Try)

open Test053 (fits)

open LevelTrial096 (portsOf)

open Draw054 (gates draw)

open JointReading096 (score)

open TwoInputs096 (answer)

theorem column (a : Family) :
    score a [0]= -count a true ∧ score a [1]= -count a false ∧
    score a [2]=count a true ∧ score a [3]=count a false := by
  induction a with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons i a ih =>
    have s (j : Phase) : score (i::a) [j] = answer (i,j)+score a [j] := by
      simp [JointReading096.score]
    have t (b : Bool) : count (i::a) b=(if gates i (0,b) then 1 else -1)+count a b := rfl
    have z : (answer (i,0)= -(if gates i (0,true) then 1 else -1)) ∧
        (answer (i,1)= -(if gates i (0,false) then 1 else -1)) ∧
        (answer (i,2)= (if gates i (0,true) then 1 else -1)) ∧
        (answer (i,3)= (if gates i (0,false) then 1 else -1)) := by
      fin_cases i <;> decide +kernel
    simp only [s,t,z.1,z.2.1,z.2.2.1,z.2.2.2,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2]
    constructor <;> first | omega | simp [add_comm]

theorem two (a c : Family) : (score a [0]=score c [0] ∧ score a [1]=score c [1]) ↔
    famNum (draw a)=famNum (draw c) := by
  rw [←same_counts_iff_same_number,(column a).1,(column c).1,(column a).2.1,(column c).2.1]
  simp only [neg_inj]
  constructor
  · rintro ⟨h,j⟩ ⟨i,b⟩
    fin_cases i
    cases b
    · exact j
    · exact h
  · exact fun h => ⟨h (0,true),h (0,false)⟩

theorem several (a : Family) (i : Phase) (b : Family) :
    score a (i::b)=score a [i]+score a b := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    have j (c : Family) : score (p::a) c=(c.map fun y => answer (p,y)).sum+score a c := rfl
    rw [j,j,j,ih]
    simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
    ring

theorem any (a c : Family) :
    (∀ b, score a b=score c b) ↔ famNum (draw a)=famNum (draw c) := by
  refine ⟨fun f => (two a c).mp ⟨f _,f _⟩,fun f b => ?_⟩
  obtain ⟨e,g⟩ := (two a c).mpr f
  induction b with
  | nil => simp [JointReading096.score]
  | cons i b ih =>
    rw [several a i b,several c i b,ih]
    have k : score a [i]=score c [i] := by
      fin_cases i
      · exact e
      · exact g
      · change score a [2]=score c [2]
        rw [(column a).2.2.1,(column c).2.2.1]
        rw [(column a).1,(column c).1] at e
        omega
      · change score a [3]=score c [3]
        rw [(column a).2.2.2,(column c).2.2.2]
        rw [(column a).2.1,(column c).2.1] at g
        omega
    rw [k]

theorem actual {a b c : Family} {u v : List Try} (ha : a.length≤2) (hb : b.length≤2)
    (hc : c.length≤2) (e : fits a b u) (p : fits c b v) :
    point 2 (Once096.full a b u)=point 2 (Once096.full c b v) ↔ score a b=score c b := by
  rw [←Exchange053.original,←Exchange053.original]
  constructor
  · intro h
    have x := ((Width053.sameFour (ends ha hb e 1) (ends hc hb p 1)).mp h).2
    rw [Width053.value,Width053.value] at x
    exact (JointReading096.pairs 2 four.ge 2 2 a b).symm.trans
      (x.trans (JointReading096.pairs 2 four.ge 2 2 c b))
  · intro h
    exact (Test053.criterion 1).mpr rfl a b c b ha hb hc hb u v e p h 2

end Astra.Partner054
