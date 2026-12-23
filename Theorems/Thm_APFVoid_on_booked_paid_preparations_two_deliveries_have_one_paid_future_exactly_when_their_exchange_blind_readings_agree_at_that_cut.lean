/-
name: APFVoid_on_booked_paid_preparations_two_deliveries_have_one_paid_future_exactly_when_their_exchange_blind_readings_agree_at_that_cut
title: On booked paid preparations two deliveries have one paid future exactly when their exchange-blind readings agree at that cut
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. atCut: a knock of either member before the delivery is a paid word and turns the setting so.
 2. sameCut, eitherTime: two deliveries at one cut have one paid future exactly when the readings agree there; alike at one of two cuts, exactly when the products agree; at both, exactly when the arrays do.
 3. budget: each delivery is three epsilon. necessary: whatever a fixed final word can tell at a cut is fixed by the reading at that cut.
note: The preparations are paid and booked on one grid. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheDeliveryAtOnceOrAfterAKnockAndWhatAFixedFinalWordCanTellThere
import Theorems.Thm_APFVoid_what_can_be_told_both_at_once_and_after_a_knock_from_an_exchange_blind_reading_is_a_label_of_the_four_products_and_the_two_cuts_give_the_array
import Definitions.Def_APFVoid_TheLitHeadingCellOfTwoSignPairsAKnockOfEitherAndTheExchangeBlindKey

set_option autoImplicit false

namespace Astra.CommonRead316

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Keep233 Seeker.Sheet222 Seeker.Knock132

open Seeker.Meet317 (Local raw)

open Astra.SumKeeper316 Astra.ExchangeMates316 Astra.KnockAfterKeeper316

variable {C : NNReal} {hr : Respects C} {x t u : Room} {w v : Local}

theorem atCut (p : paid C hr x w t) (d : Option Bool) :
    paid C hr x (delay w d) (place t d) ∧ (place t d).1 = t.1 ∧
      signs (place t d) = advance d (signs t) := by
  cases d with
  | none => exact ⟨p,rfl,rfl⟩
  | some i =>
    cases i with
    | false => exact ⟨turnPaid p 0,rfl,Prod.ext (signTurn _ p.2.2.1.2.2 0) (signOther _ 0 1 (by decide))⟩
    | true => exact ⟨turnPaid p 1,rfl,Prod.ext (signOther _ 1 0 (by decide)) (signTurn _ p.2.2.1.2.2 1)⟩

theorem sameCut (p : paid C hr x w t) (q : paid C hr x v u)
    (bt : booked t) (bu : booked u) (grid : t.1 = u.1) (d : Option Bool) :
    futures C x (deliver w d) (deliver v d) ↔
    key (advance d (signs t)) = key (advance d (signs u)) := by
  obtain ⟨pt,g,a⟩ := atCut p d
  obtain ⟨pu,h,b⟩ := atCut q d
  have bp : booked (place t d) := by unfold booked; rw [g]; exact bt
  have bq : booked (place u d) := by unfold booked; rw [h]; exact bu
  rw [← a,← b]
  have mat (s : Room) : joint s.2 = array (signs s) := raw s
  exact (exactOneNumber pt pu bp bq (g.trans (grid.trans h.symm))).trans (by rw [mat,mat]; rfl)

theorem eitherTime (p : paid C hr x w t) (q : paid C hr x v u)
    (bt : booked t) (bu : booked u) (grid : t.1 = u.1) (i : Bool) :
    let now := futures C x (deliver w none) (deliver v none)
    let later := futures C x (deliver w (some i)) (deliver v (some i))
    ((now ∨ later) ↔ lamp (signs t) = lamp (signs u)) ∧
    ((now ∧ later) ↔ array (signs t) = array (signs u)) := by
  dsimp only
  rw [sameCut p q bt bu grid none,sameCut p q bt bu grid (some i)]
  exact twoCuts i _ _

theorem budget (p : paid C hr x w t) (bt : booked t) (d : Option Bool) :
    ∀ ε, Seeker.Price086.bill86 ε (deliver w d) = 3*ε := by
  obtain ⟨q,g,_⟩ := atCut p d
  have b : booked (place t d) := by unfold booked; rw [g]; exact bt
  exact (funded q b true).1.2.2.2.2.1

theorem necessary (p : paid C hr x w t) (bt : booked t)
    (d : Option Bool) (F : Setting → Bool) (obs : readable C hr x d F)
    (a b : Setting) (eq : key (advance d a) = key (advance d b)) : F a = F b := by
  obtain ⟨k,test,answer⟩ := obs
  obtain ⟨v,s,ps,g,al,ar,_⟩ := sixteen p a.1 a.2
  obtain ⟨v',s',ps',h,bl,br,_⟩ := sixteen p b.1 b.2
  have bs : booked s := by unfold booked; rw [g]; exact bt
  have bs' : booked s' := by unfold booked; rw [h]; exact bt
  have ls : signs s = a := Prod.ext al ar
  have rs : signs s' = b := Prod.ext bl br
  have same : futures C x (deliver v d) (deliver v' d) :=
    (sameCut ps ps' bs bs' (g.trans h.symm) d).mpr (by rwa [ls,rs])
  have truth := ((answer ps bs).symm.trans (same test)).trans (answer ps' bs')
  rw [ls,rs] at truth
  exact Bool.eq_iff_iff.mpr truth

end Astra.CommonRead316
