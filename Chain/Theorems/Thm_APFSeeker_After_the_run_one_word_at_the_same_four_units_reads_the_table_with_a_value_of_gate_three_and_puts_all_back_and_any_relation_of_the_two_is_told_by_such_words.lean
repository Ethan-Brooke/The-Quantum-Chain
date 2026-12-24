/-
name: APFSeeker_After_the_run_one_word_at_the_same_four_units_reads_the_table_with_a_value_of_gate_three_and_puts_all_back_and_any_relation_of_the_two_is_told_by_such_words
title: After the run one word at the same four units reads the table with a value of gate three and puts all back, and any relation of the two is told by such words
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 364 (Closet seeker/364), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. look_run, look_cost: gate two or gate three shown and put back.
 2. test_exact, test_bill, test_paid, test_future: the pair of answers, and later words as before.
 3. any_relation: any table of yes and no.
note: On the original serving trial with a supplied table of links. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_ALookAtGateTwoOrThreeThroughAListedCell
import Theorems.Thm_APFSeeker_Any_pairing_of_order_with_table_can_be_had_by_offering_two_words_of_which_exactly_one_is_allowed_yet_no_word_that_is_common_to_both_tables_drives_the_ring_by_the_record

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

private theorem twiceSwap (q : Bool) (m : Mem) : swapMark q (swapMark q m) = m := by
  cases q <;> refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> rfl

private theorem complementary (z : St) (h : held z) :
    z.2 2 = true ↔ z.2 3 = false := by
  rcases OwnMotion.four z h with rfl|rfl|rfl|rfl <;> decide

theorem look_run (q : Bool) (s z : StQ gTwo) (h : held (bank s.2 1)) :
    Executes stepQO (look q) s z ↔ (bank s.2 1).2 3 = q ∧ s = z := by
  have test : value ((swapMark q s.2).1 0) = true ↔ (bank s.2 1).2 3 = q := by
    cases q
    · exact complementary _ h
    · exact Iff.rfl
  have back : (s.1,swapMark q (swapMark q s.2)) = s := by rw [twiceSwap]
  constructor
  · rintro ⟨_,⟨_,rfl⟩,_,⟨r,rfl⟩,_,⟨_,rfl⟩,e⟩
    exact ⟨test.mp r,back.symm.trans e⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_,⟨trivial,rfl⟩,_,⟨test.mpr a,rfl⟩,_,⟨trivial,rfl⟩,back⟩

theorem look_cost (q : Bool) : charge (look q) ⊆ keys := by
  have sub (f : APFMark.Words.Fr G G) : keptFrag gTwo _ _ (.marks gTwo.1 f) ⊆ keys := by
    intro v hv
    rw [keptFrag] at hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
    rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    fin_cases i <;> simp [inlE,inrE]
  change keptFrag gTwo _ _ (.marks gTwo.1 (.wire G (swapWire q))) ∪
      (keptFrag gTwo _ _ (.marks gTwo.1 (.read G 0)) ∪
      (keptFrag gTwo _ _ (.marks gTwo.1 (.wire G (swapWire q))) ∪ ∅)) ⊆ keys
  exact Finset.union_subset (sub _) (Finset.union_subset (sub _)
    (Finset.union_subset (sub _) (Finset.empty_subset _)))

theorem test_exact (hc : 1 ≤ C) (b : Bool) (k : Fin 2) (a o d q : Bool) (z : StQ gTwo) :
    Executes stepQO (testPair d q) (endpoint a k o) z ↔
      (d = a ∧ bit13 k o = q) ∧ endpoint a k o = z := by
  have h : held (bank (endpoint a k o).2 1) := ((EchoTiming.both hc b k).1 o).2.2.1.2.2 1
  rw [testPair,executes_append]
  constructor
  · rintro ⟨_,⟨_,⟨e,rfl⟩,rfl⟩,r⟩
    obtain ⟨t,u⟩ := (look_run q _ _ h).mp r
    exact ⟨⟨(retained a k d).1.mp e,t⟩,u⟩
  · rintro ⟨⟨rfl,e⟩,rfl⟩
    exact ⟨_,(afterwards hc b k _ _ _).1.mpr rfl,(look_run q _ _ h).mpr ⟨e,rfl⟩⟩

theorem test_bill (hc : 1 ≤ C) (b : Bool) (k : Fin 2) (a o q : Bool) :
    charge ((respond k a o).append (testPair a q)) = spent a ∧
    ∀ ε, bill86 ε ((respond k a o).append (testPair a q)) = 4*ε := by
  have h := (afterwards hc b k a o a).2.1
  rw [charge_append] at h
  have sub : charge (look q) ⊆ spent a :=
    Finset.Subset.trans (look_cost q) (Finset.subset_insert _ _)
  have e : charge ((respond k a o).append (testPair a q)) = spent a := by
    rw [testPair,charge_append,charge_append,← Finset.union_assoc,h,Finset.union_eq_left.mpr sub]
  refine ⟨e,fun ε => ?_⟩
  change ε * calibration gTwo (charge _) = _
  rw [e,(price a).2.2,mul_comm]

theorem test_paid (hc : 1 ≤ C) (b : Bool) (k : Fin 2) (a o d q : Bool) :
    InClassQO C gTwo (launch (table a) b) ⟨gTwo,(respond k a o).append (testPair d q)⟩ ↔
      (d = a ∧ bit13 k o = q) ∧ 4 ≤ cap C gTwo := by
  rw [later hc b k a o]
  have eq : spent a ∪ charge (testPair a q) = spent a := by
    have h := (test_bill hc b k a o q).1
    rwa [charge_append,(costs hc b k a o).2.1] at h
  constructor
  · rintro ⟨⟨z,h⟩,p⟩
    obtain ⟨⟨rfl,t⟩,_⟩ := (test_exact hc b k a o d q z).mp h
    exact ⟨⟨rfl,t⟩,by rwa [eq,(price _).2.2] at p⟩
  · rintro ⟨⟨rfl,t⟩,p⟩
    exact ⟨⟨_,(test_exact hc b k _ o _ q _).mpr ⟨⟨rfl,t⟩,rfl⟩⟩,by rwa [eq,(price _).2.2]⟩

theorem test_future (hc : 1 ≤ C) (b : Bool) (k : Fin 2) (a o : Bool)
    {t : Ctx} (v : Word Fr gTwo t) :
    InClassQO C gTwo (launch (table a) b)
      ⟨t,((respond k a o).append (testPair a (bit13 k o))).append v⟩ ↔
      (∃ z, Executes stepQO v (endpoint a k o) z) ∧
      calibration gTwo (spent a ∪ charge v) ≤ cap C gTwo := by
  have r := (run_response hc b k a a o _).mpr ⟨rfl,rfl⟩
  have u := (test_exact hc b k a o a (bit13 k o) _).mpr ⟨⟨rfl,rfl⟩,rfl⟩
  have j := (executes_append stepQO _ _ _ _).mpr ⟨_,r,u⟩
  rw [Seeker.Trial142.suffix C _ j v,(test_bill hc b k a o _).1]

/-- Any prescribed truth table on the two readouts is realized as the
    support of a family of at most four positive tests. -/
theorem any_relation (hc : 1 ≤ C) (fit : 4 ≤ cap C gTwo) (b : Bool)
    (k : Fin 2) (a o : Bool) (P : Bool → Bool → Prop) :
    (∃ d q, P d q ∧ InClassQO C gTwo (launch (table a) b)
        ⟨gTwo,(respond k a o).append (testPair d q)⟩) ↔ P a (bit13 k o) := by
  constructor
  · rintro ⟨d,q,p,h⟩
    obtain ⟨⟨rfl,rfl⟩,_⟩ := (test_paid hc b k a o d q).mp h
    exact p
  · intro p
    exact ⟨a,bit13 k o,p,(test_paid hc b k _ _ _ _).mpr ⟨⟨rfl,rfl⟩,fit⟩⟩

end Ports364
