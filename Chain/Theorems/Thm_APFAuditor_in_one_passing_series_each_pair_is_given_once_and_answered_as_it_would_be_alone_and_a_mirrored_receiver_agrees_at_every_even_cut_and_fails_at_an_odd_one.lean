/-
name: APFAuditor_in_one_passing_series_each_pair_is_given_once_and_answered_as_it_would_be_alone_and_a_mirrored_receiver_agrees_at_every_even_cut_and_fails_at_an_odd_one
title: In one passing series each pair is given once and answered as it would be alone, and a mirrored receiver agrees at every even cut and fails at an odd one
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 236, 21 December 2026, Closet auditor/236; research, carried under record 196. Definitions are placed apart from theorems. One proof step is done by counting, in place of a raised limit. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. prepareAgain, location, each: at some cut of the one word each of the sixteen pairs stands, and the next use answers it with the paid futures of a fresh delivery.
 2. evenCuts, misses, contrast: the receiver that reads the second less the first has the same cuts as the right one at all nine even places. At the fifth use one paid question tells them apart.
note: So a check at the halves and ends would let the mirror pass. P10 is not derived and stays counted, once. The room is the original two-ring room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_WhereAPairStandsInTheOneSeriesAndTheMirroredReceiver
import Theorems.Thm_APFAuditor_one_fixed_series_of_sixteen_uses_from_rest_passes_exactly_when_it_repeats_every_four_cuts_and_not_every_two_and_it_visits_all_sixteen_pairs
import Definitions.Def_APFAuditor_OneFixedSeriesOfSixteenUsesFromRestAndWhatIsAskedAtItsCuts

set_option autoImplicit false

namespace Seeker.Audit236

open Seeker.Cancel321

open Seeker.Effects321 Seeker.Duty321

open Seeker.Trial320

open Seeker.Other319 (mirror lead)

open Seeker.Serial319 (fine doubleRoom doubleWord)

open Seeker.Pack320 Seeker.Meet317

open Seeker.Close318

open APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316

open Seeker.Reuse116 (remaining)

open Seeker.Families090 (cellTest90)

open Astra.RecordRefinement316 Astra.Apparatus316

open APFSib.JointSheets

open Seeker.Frame194 (swapCtx exchangeRoom)

variable {t : Room} {v : Offer}

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)

open APFOne.OccupiedFlight (charge charge_append)

open APFOccupant.AnyRings APFOccupant.RingWords

open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)

open Seeker.Pair083 (named83)

open Seeker.Return (cls satisfies)

open Seeker.Price086 (bill86)

variable {y : Room}

open Whole335 Cycle326 Contact326

open Inside335

open Seeker.Fifth321 (oldBit)

variable {F : Receiver}

theorem prepareAgain (p : paid C hr x w s) (m : Signs) :
    paid C hr x (Feed335.setup false m w) (Feed335.loaded false m s) ∧
    (Feed335.loaded false m s).1 = s.1 ∧
    patternOf (Feed335.loaded false m s) = offerAt m (patternOf s) := by
  obtain ⟨d,g,e⟩ := Feed335.turns p (Six335.count m)
  obtain ⟨a,j,h⟩ := Run326.alone d (Six335.extra m)
  have one : signAt (moved (Six335.count m) s) 0 =
      spin^[Six335.count m] (signAt s 0) := congrArg Prod.fst e
  have two : signAt (moved (Six335.count m) s) 1 = signAt s 1 := congrArg Prod.snd e
  rw [one,two] at h
  exact ⟨a,j.trans g,h⟩

theorem location (h : clocked F) (a : Pattern) :
    ∃ n m, tape.take (n+1) = tape.take n ++ [m] ∧ offerAt m (cut F n) = a := by
  obtain ⟨i,m,e⟩ := (sixteen h).2 a
  refine ⟨i.val + 4 * Six335.count m,m,?_,?_⟩
  · rcases m with ⟨j,k⟩
    fin_cases i <;> cases j <;> cases k <;> decide
  · have e1 := h.1 i.val (by omega)
    have e2 := h.1 (i.val+4) (by omega)
    have e3 := h.1 (i.val+8) (by omega)
    refine (congrArg (offerAt m) ?_).trans e
    rcases m with ⟨j,k⟩
    cases j <;> cases k
    · rfl
    · exact e3.trans (e2.trans e1)
    · exact e1
    · exact e2.trans e1

theorem each (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (h : oneRun C x w F) (a : Pattern) : occurs C hr x w s F a := by
  obtain ⟨n,m,e,j⟩ := location ((observed p f b F).mp h) a
  obtain ⟨d,g,i⟩ := actual p f b F rest (tape.take n)
  obtain ⟨t,r,u⟩ := prepareAgain d m
  obtain ⟨v,o,k⟩ := Wire336.run t F
  have aim := u.trans ((congrArg (offerAt m) i).trans j)
  have hit := k.trans (congrArg F aim)
  obtain ⟨d₁,g₁,i₁⟩ := actual p f b F a []
  have pr := prefixBound F w (n+1)
  unfold series at pr
  rw [e,List.foldl_append,List.foldl_cons,List.foldl_nil] at pr
  refine ⟨_,_,_,pr,t,r.trans g,aim,v,o.trans (r.trans g),hit,?_⟩
  exact (Held320.samePattern v d₁ ((o.trans (r.trans g)).trans g₁.symm)
    (hit.trans i₁.symm)).2.1

theorem evenCuts (i : Fin 9) : cut opposite (2*i.val) = cut direct (2*i.val) := by
  fin_cases i <;> decide

theorem misses : ¬ clocked opposite := by
  intro h
  exact (by decide : cut opposite 5 ≠ cut opposite 1) (h.1 1 (by decide))

theorem contrast (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base) :
    oneRun C x w direct ∧ oneRun C x w splitWire ∧ ¬ oneRun C x w opposite ∧
    (∀ i : Fin 9, remaining C x (series opposite w rest (tape.take (2*i.val))) =
      remaining C x (series direct w rest (tape.take (2*i.val)))) ∧
    ¬ remaining C x (series direct w rest (tape.take 5)) ⟨gTwo,oldBit⟩ ∧
    paid C hr x ((series opposite w rest (tape.take 5)).append oldBit)
      (endRoom opposite s rest (tape.take 5)) := by
  refine ⟨(observed p f b _).mpr (loops working (by decide)),
    (observed p f b _).mpr (loops bothUsed.1 (by decide)),
    fun e => misses ((observed p f b _).mp e),?_,?_,?_⟩
  · intro i
    obtain ⟨d,g,j⟩ := actual p f b opposite rest (tape.take (2*i.val))
    obtain ⟨t,k,e⟩ := actual p f b direct rest (tape.take (2*i.val))
    exact (Held320.samePattern d t (g.trans k.symm) (j.trans ((evenCuts i).trans e.symm))).2.1
  · obtain ⟨d,_,j⟩ := actual p f b direct rest (tape.take 5)
    have dark : (signAt (endRoom direct s rest (tape.take 5)) 1).2 = false :=
      (congrArg (fun z : Pattern => z.2.2) j).trans (by decide)
    exact fun e => Bool.false_ne_true (dark.symm.trans ((Serial326.actualRead d).1.mp e))
  · obtain ⟨d,_,j⟩ := actual p f b opposite rest (tape.take 5)
    exact (Serial326.actualRead d).2 ((congrArg (fun z : Pattern => z.2.2) j).trans (by decide))

end Seeker.Audit236
