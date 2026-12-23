/-
name: APFVoid_two_incoming_histories_with_one_paid_future_before_the_keeper_have_one_raw_array
title: Two incoming histories with one paid future before the keeper have one raw array
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 beforeKeeper: on booked paid preparations of one grid, if every paid continuation of the two agrees before the keeper, their raw arrays are the same.
note: It is one way only: nothing is said that one array makes one paid future. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_on_booked_paid_preparations_two_deliveries_have_one_paid_future_exactly_when_their_exchange_blind_readings_agree_at_that_cut
import Definitions.Def_APFVoid_TheDeliveryAtOnceOrAfterAKnockAndWhatAFixedFinalWordCanTellThere

set_option autoImplicit false

namespace Astra.CommonRead316

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Meet317 (Local)

open Astra.SumKeeper316 Astra.ExchangeMates316

private theorem appendTest {C : NNReal} {x : Room} {w v : Local}
    (e : futures C x w v) (k : Local) : futures C x (w.append k) (v.append k) := by
  intro n t
  simp only [Word.append_assoc]
  exact e _

private theorem afterDelivery {C : NNReal} {x : Room} {w v : Local}
    (e : futures C x w v) (d : Option Bool) : futures C x (deliver w d) (deliver v d) := by
  have delayed : futures C x (delay w d) (delay v d) := by
    cases d with
    | none => exact e
    | some i => exact appendTest e _
  intro k test
  simp only [deliver,watched,prefixWord,made,Word.append_assoc]
  exact delayed _

/-- The full incoming continuation profile permits both delivery times.
    This lower bound makes no claim that eight arrays exhaust that profile. -/
theorem beforeKeeper {C : NNReal} {hr : Respects C} {x t u : Room} {w v : Local}
    (p : Seeker.Self232.paid C hr x w t) (q : Seeker.Self232.paid C hr x v u)
    (bt : booked t) (bu : booked u) (grid : t.1 = u.1) (e : futures C x w v) :
    array (signs t) = array (signs u) :=
  ((eitherTime p q bt bu grid false).2).mp ⟨afterDelivery e none,afterDelivery e (some false)⟩

end Astra.CommonRead316
