/-
name: APFVoid_with_the_coupling_wire_left_out_the_question_at_cell_17_after_one_knock_of_each_is_refused_and_with_it_allowed_on_both_original_launches
title: With the coupling wire left out the question at cell 17 after one knock of each is refused, and with it allowed, on both original launches
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 named: from one paid cut, the joint of Seeker 342 allows the question after the one's knock and the other's; with the coupling left out it is refused, and allowed after two of the second's.
note: So the coupling, and not the rest of the trial, carries the first's knock to the answer. That a joint has such a coupling is a premise. P10 is not derived and stays counted, once. The room is the original one of 097 or 316, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoKnocksInTurnWithTheCouplingWireLeftOut
import Theorems.Thm_APFSeeker_one_crossing_at_a_settled_modulator_is_one_forward_quarter_turn_and_one_fixed_wire_gives_it_to_both_rings_from_either_side
import Definitions.Def_APFSeeker_S342_TheContactThatPassesAWaitingChangeToTheOtherDrive

set_option autoImplicit false

namespace Astra.Cell17OriginalJoint

open APFOne Seeker

open Seeker.Dispatch (Room)

open Seeker.Refine314 (Offer)

open Seeker.Keep233 (signAt spin signOther)

open Seeker.Self232 (paid)

open Seeker.Reuse116 (remaining)

open Seeker.Cancel321 (base)

open Seeker.Fifth321 (oldBit)

open Seeker.Control342 (localWord localEnd)

open Seeker.Domain089 (serveThenSettle89)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

open Astra.Apparatus316

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

/-- Keep the physical input and four settling updates per ring from 342.
    With the coupling wire omitted, the returned ring advances on pin 1. -/
private theorem localStep (p : paid C hr x w s) (k : Fin 2) :
    paid C hr x (w.append (localWord k)) (localEnd k s) ∧
    signAt (localEnd k s) 1 = (if k = 1 then spin (signAt s 1) else signAt s 1) := by
  obtain ⟨run, same, _⟩ := Control342.withoutWire p k
  have hit := Native342.hit p k
  have h := congrArg Prod.snd (Held320.recoverPattern run hit.1 same)
  refine ⟨run, h.trans ?_⟩
  fin_cases k
  · exact signOther s 0 1 (by decide)
  · exact (Native342.hit p 1).2.2.2

private theorem localRead (p : paid C hr x w s) (rest : signAt s 1 = base) (k : Fin 2) :
    localTest C hr x w s k := by
  obtain ⟨one, signOne⟩ := localStep p k
  obtain ⟨two, signTwo⟩ := localStep one 1
  obtain ⟨enabled, read⟩ := Serial326.actualRead two
  have bit : (signAt (localEnd 1 (localEnd k s)) 1).2 = true ↔ k = 1 := by
    rw [signTwo, signOne, rest]
    fin_cases k <;> decide
  exact ⟨two, enabled.trans bit, fun h => read (bit.mpr h)⟩

/-- Both protocols start at the very same paid cut on each named B06 launch.
    The coupled protocol admits cell 17 after AB. With the wire omitted, AB
    disables the read and BB admits it. No direction or shared-turn law is a
    hypothesis of the comparison. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
    let hr := Prediction312.respects hc
    let x := start site b named83
    ∃ (extra : Offer) (s : Room),
      let w := serveThenSettle89.append extra
      paid C hr x w s ∧ signAt s 0 = base ∧ signAt s 1 = base ∧
      paid C hr x ((Train342.word w [true,false]).append oldBit)
        (Train342.room s [true,false]) ∧
      (∀ k : Fin 2, localTest C hr x w s k) := by
  intro hr x
  obtain ⟨_, _, _, _, _, _, _, _, _, extra, s, p, _, left, right, _⟩ :=
    Result342.named C hc b
  exact ⟨extra, s, p, left, right, (Test342.double p left right true false).2.2.2,
    localRead p right⟩

end Astra.Cell17OriginalJoint
