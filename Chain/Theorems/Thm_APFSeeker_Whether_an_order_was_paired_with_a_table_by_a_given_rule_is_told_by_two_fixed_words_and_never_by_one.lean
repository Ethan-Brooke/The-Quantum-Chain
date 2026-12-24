/-
name: APFSeeker_Whether_an_order_was_paired_with_a_table_by_a_given_rule_is_told_by_two_fixed_words_and_never_by_one
title: Whether an order was paired with a table by a given rule is told by two fixed words and never by one
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 364 (Closet seeker/364), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. order_key, two_suffice: two words, fixed beforehand.
 2. one_impossible: no one word, of any length.
 3. one_trial: with one of them the state and all that may follow are kept.
note: On the original serving trial with a supplied table of links. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheTwoWordsThatCompareOrderAndTableByARule
import Theorems.Thm_APFSeeker_After_the_run_one_word_at_the_same_four_units_reads_the_table_with_a_value_of_gate_three_and_puts_all_back_and_any_relation_of_the_two_is_told_by_such_words
import Definitions.Def_APFSeeker_ALookAtGateTwoOrThreeThroughAListedCell

set_option autoImplicit false

namespace Ports364

open PhaseRetention

open Blank362 (branch offered available answer sameFutures forecast_ready)

open APFSib.HeldRingWorld (Hold)

open CausalOrder

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf knockSecondWire)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

open Seeker.Price086 (bill86)

open Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Meet317

open APFBuilder.OccupantRebuilt (ringsOf ofMarks)

open RawRotation (PairState)

open WireCheck (tracks raw raw_out)

open ReentryStudy OwnMotion ServedStudy CompletionStudy

open APFSib.E4AsWritten (TurnsSome)

open APFPaper5.K1.SideAndRing (knock St)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open APFSib.Basement (HeldOnD ReEnters)

open WireCheck (Mem G)

open APFPaper6 APFPaper6.TurnRule3 APFOne.Quarter

open APFOne.TubeForm (tubeFormLinks)

open APFSib.Undoing (nudgedTube)

open Seeker.TrialField140 (liftRoom)

open Seeker.Trial142 (served reached flight)

open Seeker.Link226 (near echo table arrive finish)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

open Seeker.Prediction312 (respects)

open Blank362 (screen interruption early)

open Seeker.Families090 (cellTestKeys90)

open Seeker.TrialField140 (noFirst liftRun)

open Seeker.Trial142 (flightRun flightCharge carried)

open EchoTiming (launch cut)

/-- On a given intervention bank, the settled bit separates both orders. -/
theorem order_key (hc : 1 ≤ C) (b : Bool) (k : Fin 2) (o u : Bool) :
    bit13 k o = bit13 k u ↔ o = u := by
  have j : bit13 k false ≠ bit13 k true := by
    intro e
    apply (EchoTiming.both hc b k).2
    rw [(Blank362.reading ((EchoTiming.both hc b k).1 false)).1,
      (Blank362.reading ((EchoTiming.both hc b k).1 true)).1]
    exact iff_of_eq (congrArg (fun t => t = true) e)
  constructor
  · intro e
    cases o <;> cases u
    · rfl
    · exact (j e).elim
    · exact (j e.symm).elim
    · rfl
  · rintro rfl
    rfl

theorem two_suffice (hc : 1 ≤ C) (fit : 4 ≤ cap C gTwo)
    (b : Bool) (k : Fin 2) (f : Bool → Bool) (a o : Bool) :
    (∃ d, InClassQO C gTwo (launch (table a) b)
      ⟨gTwo,(respond k a o).append (compareWith k f d)⟩) ↔ o = f a := by
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨⟨e,t⟩,_⟩ := (test_paid hc b k a o d (bit13 k (f d))).mp h
    exact ((order_key hc b k _ _).mp t).trans (congrArg f e)
  · rintro rfl
    exact ⟨a,(test_paid hc b k a (f a) a (bit13 k (f a))).mpr ⟨⟨rfl,rfl⟩,fit⟩⟩

/-- No single fixed typed continuation, even if it may end elsewhere,
    recognizes either nonconstant pairing by whole-history admission. -/
theorem one_impossible (hc : 1 ≤ C) (b : Bool) (k : Fin 2) (f : Bool → Bool)
    (sep : f false ≠ f true) {t : Ctx} (v : Word Fr gTwo t) :
    ¬ ∀ a o, InClassQO C gTwo (launch (table a) b)
      ⟨t,(respond k a o).append v⟩ ↔ o = f a := by
  intro h
  have e := crossed_after hc b k false true (f false) (f true) v
    ((h false _).mpr rfl) ((h true _).mpr rfl)
  exact sep ((h false _).mp e).symm

/-- At each successful comparison the exact reached state, the full
    task and all subsequent admitted histories survive at their old cost. -/
theorem one_trial (hc : 1 ≤ C) (fit : 4 ≤ cap C gTwo)
    (b : Bool) (k : Fin 2) (f : Bool → Bool) (a : Bool) :
    let r := respond k a (f a)
    let c := r.append (compareWith k f a)
    let y := endpoint a k (f a)
    Executes stepQO c (launch (table a) b) y ∧
    InClassQO C gTwo (launch (table a) b) ⟨gTwo,c⟩ ∧
    Seeker.Return.satisfies C (respects hc) (y.1.1,y.2) ∧
    charge c = spent a ∧ (∀ ε, bill86 ε c = 4*ε) ∧
    ∀ {t : Ctx} (v : Word Fr gTwo t),
      InClassQO C gTwo (launch (table a) b) ⟨t,c.append v⟩ ↔
        InClassQO C gTwo (launch (table a) b) ⟨t,r.append v⟩ := by
  have r := (run_response hc b k a a (f a) _).mpr ⟨rfl,rfl⟩
  have u := (test_exact hc b k a (f a) a (bit13 k (f a)) _).mpr ⟨⟨rfl,rfl⟩,rfl⟩
  have cost := test_bill hc b k a (f a) (bit13 k (f a))
  refine ⟨(executes_append stepQO _ _ _ _).mpr ⟨_,r,u⟩,
    (test_paid hc b k a (f a) a (bit13 k (f a))).mpr ⟨⟨rfl,rfl⟩,fit⟩,
    final_task hc b k a (f a),cost.1,cost.2,?_⟩
  intro t v
  exact (test_future hc b k a (f a) v).trans (later hc b k a (f a) v).symm

end Ports364
