/-
name: APFVoid_If_the_answer_is_not_nought_the_three_cancellations_hold_and_the_reference_is_never_found_as_far_as_place_thirty_four_then_each_pair_is_met_just_once
title: If the answer is not nought, the three cancellations hold, and the reference is never found as far as place thirty four, then each pair is met just once
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 042, durability, cancellation and how often the members meet on 096 (Closet void/durability-096), 23 December 2026, 15:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 length, greatest, unpad, once, original, position, boundary, test: one round ends at eighteen and two at thirty four.
note: The bound on the reference is a premise. P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AListOfPairsWithEmptyTurnsAndWhereItsReferenceIsFound
import Theorems.Thm_APFVoid_If_the_same_pairs_are_met_whatever_the_phases_then_the_three_cancellations_hold_exactly_when_all_four_pairs_are_met_equally_often_and_an_answer_not_nought_shuts_out_never
import Definitions.Def_APFVoid_TheAnswerOfARunAtOneOfTheFourSettingsAndTwoFullRounds

set_option autoImplicit false

noncomputable section

namespace Astra.Width096

open APFPaper1.Continuation APFOne

open FourChecks096 (Site Trace a b c d allOnce)

open JointReading096 (observations measured)

open JointFlight096 (Slot code)

open Diagonal096 (slots finished)

open EmissionMultiplicity (source)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal)

theorem length (p : Plan) : (active p).length≤p.length := List.length_filterMap_le _ _

variable (C : NNReal) (ok : 4≤cap C gTwo)

include ok

theorem greatest (p : Plan) :
    IsGreatest (reference C p) (2+4*p.length) := by
  simpa only [reference,send,RailReference096.reference,List.length_map,if_true] using
    JointReading096.last C ok (send p a) true

theorem unpad (p : Plan) (m : Site) : score C p m = Rounds096.test C (active p) m := by
  rw [Rounds096.realizes]
  induction p with
  | nil => rfl
  | cons i p ih =>
    simp only [score,FourChecks096.mark,FourChecks096.shot,JointReading096.decoded C ok,
      active,send,FourChecks096.slots] at ih ⊢
    cases i <;> simpa [JointReading096.unit] using ih

/-- With neutral slots allowed, a nonzero trial excludes zero rounds.
    A reference shorter than the first possible double round excludes repeats. -/
theorem once (p : Plan)
    (live : score C p a≠0)
    (cancel : score C p b=0 ∧ score C p c=0 ∧ score C p d=0)
    (edge : ∀ n ∈ reference C p, n<34) : allOnce (active p) := by
  simp only [unpad C ok] at live cancel
  have w := edge _ (greatest C ok p).1
  have bound := length p
  obtain ⟨n,k,r⟩ := (Rounds096.balanced C ok (active p)).mp cancel
  rw [Rounds096.size C ok] at live
  have e : n=1 := by omega
  exact fun i => (r i).trans e

omit ok in
theorem original (t : Trace) :
    port C t = observations C (slots t [0,0] [0,0]) true := by
  ext n
  simp only [port,observations,Set.mem_ofPred_eq,if_true]
  exact exists_congr fun q => (Diagonal096.port _ _ _ _ _ _ q).trans
    (JointReading096.paid _ _ _ _ _).symm

theorem position (t : Trace) : IsGreatest (port C t) (2+4*t.length) := by
  rw [original]
  simpa only [RailReference096.reference,slots,List.length_map,if_true] using
    JointReading096.last C ok (slots t [0,0] [0,0]) true

theorem boundary :
    IsGreatest (port C [a,b,c,d]) 18 ∧ IsGreatest (port C Rounds096.two) 34 :=
  ⟨position C ok _,position C ok _⟩

theorem test (t : Trace) (live : Rounds096.test C t a≠0)
    (cancel : Rounds096.test C t b=0 ∧ Rounds096.test C t c=0 ∧ Rounds096.test C t d=0)
    (edge : ∀ n ∈ port C t, n<34) : allOnce t := by
  have w := edge _ (position C ok t).1
  obtain ⟨n,k,r⟩ := (Rounds096.balanced C ok t).mp cancel
  rw [Rounds096.size C ok] at live
  have e : n=1 := by omega
  exact fun i => (r i).trans e

end Astra.Width096
