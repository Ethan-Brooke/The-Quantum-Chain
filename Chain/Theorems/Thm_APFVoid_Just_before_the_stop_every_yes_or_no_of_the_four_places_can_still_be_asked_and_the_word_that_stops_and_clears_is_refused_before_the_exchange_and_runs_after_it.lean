/-
name: APFVoid_Just_before_the_stop_every_yes_or_no_of_the_four_places_can_still_be_asked_and_the_word_that_stops_and_clears_is_refused_before_the_exchange_and_runs_after_it
title: Just before the stop every yes or no of the four places can still be asked, and the word that stops and clears is refused before the exchange and runs after it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 042, durability, cancellation and how often the members meet on 096 (Closet void/durability-096), 23 December 2026, 15:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 askAt, stopSwitch, matchIff, cancelled, different, port: it agrees with the full run exactly when the full answer is nought.
note: So the stop test does not show how the line came to its order. P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AQuestionOfTheFourPlacesAskedAtTheEnd
import Theorems.Thm_APFVoid_A_free_exchange_of_the_two_blocks_of_inner_marks_brings_the_line_to_where_the_stop_test_passes_with_no_meeting_made_and_doing_it_twice_gives_back_every_paid_future
import Definitions.Def_APFVoid_TheExchangeOfTheTwoBlocksOfInnerMarks

set_option autoImplicit false

noncomputable section

namespace Astra.Exit096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (W source kept)

open JointReading096 (Family finalRoom grid)

open PassBy096 (whereAt short word move swap arrived)

open NativeGuard096 (ask law fee output)

open TwoInputs096 (Phase)

open LineWire096 (tab unpack)

/-- Any Boolean question on the four original positions, chosen before
    either load, can still be answered immediately before the real stop. -/
theorem askAt (a b : Family) (n : ℕ) (C : NNReal) (f : Line096.Line → Bool) :
    InClass C gTwo source ⟨gTwo,(word a b n).append (inspect f)⟩ ↔
      f (Complete096.input a b)=true ∧ 3≤cap C gTwo := by
  have h := arrived a b n
  have cost : charge ((word a b n).append (inspect f))=keys := by
    rw [charge_append,h.2.1,inspect,Finset.union_eq_left.mpr (fee _ _)]
  rw [Banks096.price cost]
  apply and_congr_left; intro _
  constructor
  · rintro ⟨z,k⟩
    obtain ⟨s,p,q⟩ := (executes_append step _ _ _ _).mp k
    rw [(Seeker.Pair083.reached83 _ p).symm.trans (Seeker.Pair083.reached83 _ h.1)] at q
    have yes : f (swap (tab (whereAt a b n)))=true := ((law _ _ _ _).mp q).1
    rwa [h.2.2.2.2.1] at yes
  · intro yes
    refine ⟨_,(executes_append step _ _ _ _).mpr ⟨_,h.1,(law _ _ _ _).mpr ⟨?_,rfl⟩⟩⟩
    change f (swap (tab (whereAt a b n)))=true
    rwa [h.2.2.2.2.1]

/-- The exact same issued stop-and-clean word rejects before the block
    exchange and executes afterwards. No meeting contribution is needed. -/
theorem stopSwitch (a b : Family) (n : ℕ) :
    (¬∃ z, Executes step LineWire096.finish (Intact096.point a b n) z) ∧
    charge (Shield096.run move)=∅ ∧
    Executes step LineWire096.finish (whereAt a b n) ((whereAt a b n).1,kept.2) := by
  refine ⟨?_,Shield096.free _,(LineWire096.endTest _ _).mpr
    ⟨(arrived _ _ _).2.2.2.2.2,rfl⟩⟩
  rintro ⟨z,k⟩
  have bad := ((LineWire096.endTest _ _).mp k).1
  rw [(Intact096.holds _ _ _).2.2] at bad
  contradiction

theorem matchIff {a b : Family} (ha : a.length≤2) (hb : b.length≤2)
    (C : NNReal) (ok : 4≤cap C gTwo) :
    (∀ {g : Ctx} (v : Word Fr gTwo g),
     InClass C gTwo source ⟨g,(short a b).append v⟩ ↔ Once096.offer a b C v) ↔
      Once096.reading a b C=0 := by
  rw [← SameStop096.sameZero 0 ha hb C ok]
  exact forall_congr' fun _ => forall_congr' fun v => iff_congr
    (PassBy096.follows _ _ _ v) Iff.rfl

theorem cancelled (x : Phase) (b : Family) (hb : b.length≤2)
    (C : NNReal) (ok : 4≤cap C gTwo) :
    SameStop096.Ends (short [x,x+2] b) (grid 2 2 [x,x+2] b) ∧
    SameStop096.Ends (short b [x,x+2]) (grid 2 2 b [x,x+2]) := by
  have k := ContactTests096.cancel C ok x b hb
  have l := PassBy096.discharged [x,x+2] b
  have r := PassBy096.discharged b [x,x+2]
  exact ⟨⟨by rw [k.2.2.1]; exact l.1,l.2⟩,⟨by rw [k.2.2.2.1]; exact r.1,r.2⟩⟩

theorem different (C : NNReal) (ok : 4≤cap C gTwo) :
    ¬∀ {g : Ctx} (v : Word Fr gTwo g),
      InClass C gTwo source ⟨g,(short [0,0] [0,0]).append v⟩ ↔
        Once096.offer [0,0] [0,0] C v := by
  intro h
  exact SameStop096.detected 0 C ok fun v =>
    (PassBy096.follows _ _ _ v).symm.trans (h v)

theorem port (a b : Family) (C : NNReal) (way : Bool)
    (p : APFPaper6.TurnRule3.V3) (q : Bool) :
    InClass C gTwo source ⟨gTwo,(short a b).append (.single (TwoRouteCounts096.probe way p q))⟩ ↔
    runs (TwoRouteCounts096.probe way p q) (finalRoom (grid 2 2 [] [])) ∧ 4≤cap C gTwo :=
  (SameStop096.same (PassBy096.discharged a b)
    (JointFlight096.whole (grid 2 2 [] [])) rfl C _).trans (JointReading096.paid _ C way p q)

end Astra.Exit096
