/-
name: APFSeeker_Any_pairing_of_order_with_table_can_be_had_by_offering_two_words_of_which_exactly_one_is_allowed_yet_no_word_that_is_common_to_both_tables_drives_the_ring_by_the_record
title: Any pairing of order with table can be had by offering two words of which exactly one is allowed, yet no word that is common to both tables drives the ring by the record
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 364 (Closet seeker/364), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. menu, two_choices: the pairing is in the words offered.
 2. afterwards: the record can be read again at no new address.
 3. no_drive, crossed_after: a common word leaves the same marks for both records.
note: So the record does not choose the order. On the original serving trial with a supplied table of links. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_Registering_the_table_taking_the_ring_by_either_order_and_asking_at_gate_three_come_to_four_units_in_all_and_everything_later_is_billed_with_them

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

/-- At fixed launch, held intervention and link table, a two-word menu
    can pair a response with a positive read. Every assignment works. -/
theorem menu (hc : 1 ≤ C) (h4 : 4 ≤ cap C gTwo) (b : Bool) (k : Fin 2)
    (a : Bool) (code : Bool → Bool) :
    ∃! d : Bool, InClassQO C gTwo (launch (table a) b) ⟨gTwo,respond k d (code d)⟩ := by
  refine ⟨a,(admission hc b k a a (code a)).2.mpr ⟨rfl,h4⟩,fun d hd => ?_⟩
  exact ((admission hc b k a d (code d)).2.mp hd).1

/-- The exact detector entry can be read again on the same trial.
    Neither its read nor the response adds a fifth address. -/
theorem afterwards (hc : 1 ≤ C) (b : Bool) (k : Fin 2) (a o d : Bool) :
    (Executes stepQO (Word.single (read d)) (endpoint a k o) (endpoint a k o) ↔ d = a) ∧
    charge ((respond k a o).append (Word.single (read a))) = spent a ∧
    (InClassQO C gTwo (launch (table a) b)
      ⟨gTwo,(respond k a o).append (Word.single (read a))⟩ ↔ 4 ≤ cap C gTwo) := by
  have j (i : Bool) : runsQO (read i) (endpoint a k o) ↔ i = a :=
    (retained a k i).1
  have run : Executes stepQO (Word.single (read a)) (endpoint a k o) (endpoint a k o) :=
    ⟨_,⟨(j a).mpr rfl,rfl⟩,rfl⟩
  have q : charge (Word.single (read a)) = {key a} := by
    simp [charge,read,Word.single,keptByFragments,keptFrag,TiedGrid.kf,key,slot,inlE]
  have sub : spent a ∪ charge (Word.single (read a)) = spent a := by
    rw [q]
    simp [spent]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨_,⟨g,_⟩,_⟩
    exact (j d).mp g
  · rintro rfl
    exact run
  · rw [charge_append,(costs hc b k a o).2.1,sub]
  · rw [later hc b k a o,sub,(price a).2.2,and_iff_right ⟨_,run⟩]

theorem two_choices (hc : 1 ≤ C) (h4 : 4 ≤ cap C gTwo) (b : Bool) (k : Fin 2)
    (a : Bool) :
    (∀ o, InClassQO C gTwo (launch (table a) b) ⟨gTwo,respond k a o⟩) ∧
    (endpoint a k false).1 = (endpoint a k true).1 ∧
    ¬ (InClassQO C gTwo (launch (table a) b) ⟨gTwo,(respond k a false).append screen⟩ ↔
       InClassQO C gTwo (launch (table a) b) ⟨gTwo,(respond k a true).append screen⟩) := by
  refine ⟨fun o => (admission hc b k a a o).2.mpr ⟨rfl,h4⟩,rfl,?_⟩
  rw [gate hc b k a false,gate hc b k a true,and_iff_left h4,and_iff_left h4]
  exact (EchoTiming.both hc b k).2

/-- Both reached positive records are genuine and different. A common
    subsequent physical word has identical mark outputs if both runs exist. -/
theorem no_drive (hc : 1 ≤ C) (b : Bool) (k : Fin 2) (a d : Bool)
    {t : Ctx} {v : Word Fr gTwo t} {y z : StQ t}
    (r : Executes stepQO v (marked a k) y)
    (q : Executes stepQO v (marked d k) z) : y.2 = z.2 := by
  have eq := (marked_task hc b k d).2.1.trans (marked_task hc b k a).2.1.symm
  have u := EchoTiming.crossed v r q
  rw [eq] at u
  have p : y = (y.1,z.2) := Seeker.Trial142.uniqueEnd v r u
  have same := congrArg Prod.snd p
  exact same

/-- Common suffixes on the reached records still have rectangular support
    even though the spent fourth address now depends on the actual link. -/
theorem crossed_after (hc : 1 ≤ C) (b : Bool) (k : Fin 2) (a d o u : Bool)
    {t : Ctx} (v : Word Fr gTwo t)
    (h : InClassQO C gTwo (launch (table a) b) ⟨t,(respond k a o).append v⟩)
    (j : InClassQO C gTwo (launch (table d) b) ⟨t,(respond k d u).append v⟩) :
    InClassQO C gTwo (launch (table a) b) ⟨t,(respond k a u).append v⟩ := by
  obtain ⟨⟨_,r⟩,cost⟩ := (later hc b k a o v).mp h
  obtain ⟨⟨_,q⟩,_⟩ := (later hc b k d u v).mp j
  exact (later hc b k a u v).mpr ⟨⟨_,EchoTiming.crossed v r q⟩,cost⟩

end Ports364
