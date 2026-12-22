/-
name: APFVoid_with_the_mounted_inlet_the_native_record_of_the_sign_costs_five_six_or_seven_addresses_by_how_many_lane_records_are_kept
title: With the mounted inlet, the native record of the sign costs five, six or seven addresses, by how many lane records are kept
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. The inlet's lane records, none, one or two, are apart from the receiver's.
 2. The whole count is the native offer's and that number: five, six or seven for the question of opposition.
 3. At exactly five, of both settings, both words and both questions, just the matching three are allowed together.
note: The inlet is mounted from outside: its spatial connections are assumed, and an old native word cannot supply them (FiveTrials093). A conditional apparatus, not a new input. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheInletsLaneRecordsNoneOneOrTwoWithTheNativeOffersKeptSet
import Theorems.Thm_APFVoid_one_common_word_that_runs_on_both_signs_leaves_equal_books_so_the_two_offered_words_are_needed_to_record_the_sign
import Theorems.Thm_APFVoid_either_sign_leaves_its_own_positive_record_and_its_matched_reread_runs_after_the_keeper_at_four_or_five_epsilon
import Definitions.Def_APFVoid_TheComparerOnABlankLaneTheMatchedRereadAndTheWholeKeptSet

set_option autoImplicit false

namespace Astra.NativeInletBill093

open APFPaper1.Continuation APFPaper6 APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Trial150 (LocalWord)

open Seeker.Orbit101 (lapCharge101)

open Seeker.Contact (Memory)

open Seeker.Dispatch (keys)

open NativeKeeper093

open InletRecords093 (oldKey LedgerKey tag sample)

open TwoPortMarks093 (front)

open KeptSign093 (settingWord controlRoom)

open PortDelivery093 (start)

open InletControl093 (handoff command setting)

open NativeFringe093 (input)

theorem inletCount (n : Fin 3) : (ports n).card = n.val := by fin_cases n <;> decide +kernel

theorem wholeBill (w : LocalWord) (paid : charge w ⊆ keys) (n : Fin 3) (d t : Bool) :
    (total w n d t).card = (charge (offer d t)).card + n.val := by
  have sub : keys ⊆ charge (offer d t) := by
    change keys ⊆ charge (((prep d).append Seeker.Coupling.trial).append _)
    rw [charge_append,charge_append,Seeker.Coupling.cost.2.1]
    exact (Finset.subset_union_right).trans (Finset.subset_union_left)
  have dis : Disjoint ((charge (offer d t)).map oldKey) (ports n) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨j,_,e⟩ := Finset.mem_map.mp hi
    cases e
  rw [total,charge_append,Finset.union_eq_right.mpr (paid.trans sub),Finset.card_union_of_disjoint dis,
    Finset.card_map,inletCount]

theorem throughKeeper (d : Bool) : (charge (history d)).card = if d then 5 else 4 := by
  change (charge ((prep d).append Seeker.Coupling.trial)).card = _
  rw [charge_append,Seeker.Coupling.cost.2.1,prep,charge_append,acquire,charge_append,lapCharge101,
    show keys = resource gTwo (pKeepTwo TicksBeforePair.site).val from rfl,ServingMotion.original_records]
  have fee (q : APFPaper6.TurnRule3.V3) (s : Bool) : charge (.single (make q s)) = {Sum.inl (key q s)} := by
    simp [make,key,Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf,inlE]
  cases d <;> simp only [afterTag,charge_append,lapCharge101,fee] <;> decide +kernel

/-- Reuse the calibrated mounted inlet on both active settings. The native histories use only
    the supplied field and never use the setting memory to choose or read their sign mark. -/
theorem bound (m : Memory) (C : NNReal) (hr : Respects C) :
    ∃ n : Fin 4, ∀ d : Bool,
    let w := settingWord n (dial d)
    let x := controlRoom m n (dial d)
    Executes step w (start m) x ∧
    handoff x = root d x.2 ∧
    (∀ b : Bool, TwoPortMarks093.supply b x = root d x.2) ∧
    (∀ arm : Bool, KeptSign093.possible (offer arm arm) (handoff x) ↔ d=arm) ∧
    (∀ t : Bool, KeptSign093.possible (offer d t) (handoff x) ↔ d=t) ∧
    (∀ count : Fin 3, (total w count d true).card = 5 + count.val) := by
  obtain ⟨n,ok⟩ := InletControl093.controls m
  refine ⟨n,?_⟩
  intro d w x
  obtain ⟨go,fee,grid,cmd⟩ := ok (dial d)
  have raw : x.1.2 = PortFlight093.seed := congrArg Prod.snd grid
  have book : x.1.1 = (fun _ => false) := congrArg Prod.fst grid
  have mode : command x = setting (dial d) := cmd
  have eq : handoff x = root d x.2 := by
    refine Prod.ext (Prod.ext book ?_) rfl
    change InletRelay093.route (command x) x.1.2 = input d
    rw [mode,raw,InletRelay093.exactField]; cases d <;> rfl
  refine ⟨go,eq,fun b => (TwoPortMarks093.handoff b x raw).trans eq,?_,?_,?_⟩
  · intro arm; rw [eq]; exact NativeRouting093.bank d arm x.2 C hr
  · intro t; rw [eq]; exact NativeKeeper093.wholeRun d t x.2 C hr
  · intro count; rw [wholeBill w fee,addressCount]; cases d <;> rfl

/-- A concrete model at exactly five addresses. Across both preparations, both acquisition
    words and both final tests, exactly the matching triple belongs to the continuation class. -/
theorem exactlyFive (d arm t : Bool) (m : Memory) :
    InClass 3 gTwo (root d m) ⟨gTwo,offer arm t⟩ ↔ d=arm ∧ arm=t := by
  have hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow (3 : NNReal) (by norm_num)
  have capFive : cap 3 gTwo = 5 := by change (3 : NNReal) + ((1+1 : ℕ) : NNReal) = 5; norm_num
  by_cases e : d=arm
  · subst arm
    rw [admitted d t m 3 hr,capFive]
    cases d <;> cases t <;> norm_num
  · constructor
    · rintro ⟨⟨y,go⟩,_⟩
      obtain ⟨_,h,_⟩ := (executes_append step _ _ _ _).mp go
      obtain ⟨_,p,_⟩ := (executes_append step _ _ _ _).mp h
      obtain ⟨cut,a,_⟩ := (executes_append step _ _ _ _).mp p
      exact (e ((opens d arm m).mp ⟨cut,a⟩)).elim
    · exact fun h => (e h.1).elim

end Astra.NativeInletBill093
