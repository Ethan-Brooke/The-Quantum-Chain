/-
name: APFVoid_any_yes_or_no_of_the_six_exchange_blind_readings_is_one_wire_and_one_question_at_three_epsilon_at_either_delivery_time_on_both_launches
title: Any yes or no of the six exchange-blind readings is one wire and one question at three epsilon, at either delivery time, on both launches
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. paidTable: a table of yes and no on the six readings is read by one fixed wire and one question, and a yes is three epsilon for the whole trial.
 2. launched: on both original launches, for every setting, at once or after a knock of either member.
note: A no does not run and leaves no record. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheWireThatReadsAnyTableOfTheSixExchangeBlindReadings
import Theorems.Thm_APFVoid_a_yes_or_no_of_the_exchange_blind_delivery_that_crosses_on_more_than_twenty_four_of_the_thirty_two_knocks_or_on_five_named_ones_crosses_on_all
import Theorems.Thm_APFVoid_given_only_which_member_takes_which_test_a_fixed_wire_reads_the_signs_already_there_and_writes_one_pair_of_labels_that_the_older_trial_allows
import Definitions.Def_APFVoid_TheThirtyTwoKnocksTheSixReadingsAndHowManyCross
import Definitions.Def_APFVoid_TheAgreementBitTheLabelOfTheLiveSumOrDifferenceTheWireThatWritesThePairAndTheTableOfPairs

set_option autoImplicit false

namespace Astra.Interactions316

open LawsOfForm APFOne APFPaper1.Continuation Astra.CommonRead316

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local Lead wireAt runAt see)

open Astra.ExchangeMates316 Astra.KnockAfterKeeper316 Astra.SumKeeper316

open Astra.HeldCross316

private theorem mux (s : Room) (k y n : Expr) :
    see s (SettingOnly316.mux k y n) = if see s k then see s y else see s n := by
  change (see s (Seeker.Test231.allOf k y) || see s (Seeker.Test231.allOf (.cross k) n)) = _
  rw [Seeker.Meet317.both,Seeker.Meet317.both,Seeker.Meet317.invert]
  cases see s k <;> simp

/-- Each table has one fixed wire and one fixed positive query on the enhanced
    keeper. This realizes the 24-flip control as well as the 32-flip example. -/
theorem paidTable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}
    (p : paid C hr x w s) (b : booked s) (f : Fin 6 → Bool) :
    let u := (watched true w).append (inspect f)
    let yes := f (vertex (CommonRead316.signs s)) = true
    (InClass C gTwo x ⟨gTwo,u⟩ ↔ yes) ∧ (yes → ∀ ε, Seeker.Price086.bill86 ε u = 3*ε) := by
  let a := CommonRead316.signs s
  let z := runAt (testWire f) (endRoom true s)
  have q := Seeker.Meet317.applyWire (funded p b true).1 (testWire f) (fun _ => rfl)
  have known (g : Gate) : see (endRoom true s) g.expr = g.eval (bit true a.1 a.2) :=
    (interpretation _ g).trans (congrArg (fun v => g.eval v) (funext (keptBits p b true)))
  have read (d : Bool) : see (endRoom true s) (gated f d).expr = f (row d (lamp a)) :=
    (known _).trans (askTruth (f ∘ row d) a)
  have tag : see (endRoom true s) (Gate.pin 16).expr = HeldControl316.diagonal a := known _
  have h : value (z.2.2 0) = f (vertex a) := by
    change see _ (SettingOnly316.mux _ _ _) = _
    rw [mux,tag,read,read]
    change _ = f (row (HeldControl316.diagonal a) (lamp a))
    cases HeldControl316.diagonal a <;> rfl
  have test := Seeker.Cells151.readIff (.inr (0 : Fin 18)) z
  have ok (t : f (vertex a) = true) := Seeker.Meet317.attach q (Astra.RawCrossed316.query 0) z.2
    ((test z).mpr ⟨h.trans t,rfl⟩) (fun _ => rfl) (Seeker.Cells151.cost (.inr (0 : Fin 18)))
  dsimp only [inspect]
  simp only [← Word.append_assoc]
  refine ⟨⟨?_,fun t => (ok t).2.1⟩, fun t => (ok t).2.2.2.2.1⟩
  intro adm
  obtain ⟨⟨fin,go⟩,_⟩ := (q.2.2.2.2.2 _).mp adm
  exact h.symm.trans ((test fin).mp go).1

/-- Either original launch, all preparations, and the same fixed screen on
    both alternative deliveries. Each bill is for one complete successful trial. -/
theorem launched (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side : Bool)
    (a : Setting) (f : Fin 6 → Bool) :
    let x := Seeker.Source241.initial (Astra.Launch316.realInput side)
    ∃ (w : Local) (s : Room), paid C hr x w s ∧ booked s ∧ CommonRead316.signs s = a ∧
      ∀ d : Option Bool,
        let u := (deliver w d).append (inspect f)
        let yes := f (vertex (advance d a)) = true
        (InClass C gTwo x ⟨gTwo,u⟩ ↔ yes) ∧ (yes → ∀ ε, Seeker.Price086.bill86 ε u = 3*ε) := by
  intro x
  obtain ⟨w,s,p,b,l,r,_⟩ := Astra.ExchangeMates316.original C hc hr side a.1 a.2
  have sa : CommonRead316.signs s = a := Prod.ext l r
  refine ⟨w,s,p,b,sa,?_⟩
  intro d
  obtain ⟨q,g,sg⟩ := atCut p d
  have bz : booked (place s d) := by unfold booked; rw [g]; exact b
  have e := paidTable q bz f
  dsimp only at e ⊢
  rwa [sg,sa] at e

end Astra.Interactions316
