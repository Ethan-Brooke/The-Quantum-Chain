/-
APF Foundation Ledger — private research, Seeker 202
name: APFSeeker_an_original_home_making_separates_the_two_arrivals_on_the_already_spent_addresses
title: An original pair writer can distinguish the incoming histories at six keys before the joining tick
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 201, original tied grid, pair writers and Sib's two-member relay.
statement: An original pair writer can distinguish the incoming histories at six keys before the joining tick. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_serving_word_reaches_both_families_and_one_complete_future_after_the_common_making
import Definitions.Def_APFSeeker_TheHomeTestBeforeMeetingAndAFieldTestAfterTheClosingRead

set_option autoImplicit false

namespace Seeker.Shared202

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (gainPair madePairF)
open Seeker.Clock200 Seeker.Flanks201

open APFPaper6.TwoWaysGrid (madeF madeSecondF)
theorem outside {p : V3} (ne : p ≠ hub) (b : Bool) (q : V3) :
    field b p q = zeroJ := by
  have z : ∀ v, move 5 again p v = zeroJ := elsewhere 5 _ ne
  cases b
  · have x : ∀ v, madePairF hub false (move 6 again) p v = zeroJ := by
      intro v
      simp [madePairF,onlyAtJ,ne]
    simp only [field,Bool.false_eq_true,if_false,right,tickSecond,MarkGrid.tickField,x]
    rfl
  · have x : ∀ v, madeF false fifthPlace false (move 5 again) p v = zeroJ := by
      intro v
      simp only [madeF,madeSecondF,z]
      split <;> rfl
    simp only [field,if_true,right,tickSecond,MarkGrid.tickField,x]
    rfl

theorem localColumn (b : Bool) :
    left (field b) site site = left (onlyAtJ hub site (field b hub site)) site site := by
  have k (p : V3) : field b p site = onlyAtJ hub site (field b hub site) p site := by
    by_cases a : p = hub
    · subst p; simp [onlyAtJ]
    rw [outside a]; simp [onlyAtJ,a]
  exact columnStep (columnStep (columnStep k 1) 2) 0 site

theorem homeAnswers :
    gainPair false (left (field true) site site) ≠ zeroJ ∧
    gainPair false (left (field false) site site) = zeroJ := by
  rw [localColumn,localColumn,rowsA.1,rowsB.1]
  decide +kernel

theorem firstRun (b : Bool) :
    Executes step first (flank b) (carry other (left (field b))) :=
  ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem homeCheck :
    Executes step homeAsk (flank true) localEnd ∧
    ∀ y, ¬ Executes step homeAsk (flank false) y := by
  constructor
  · have k := overwrite (F := left (field true)) (x := other)
      (fifthEntry site (Or.inl rfl)) homeAnswers.1 rfl
    exact (executes_append step first (.single (writer site)) _ _).mpr
      ⟨_,firstRun true,localEnd,k,rfl⟩
  · intro y h
    obtain ⟨x,g,k⟩ := (executes_append step first (.single (writer site)) _ _).mp h
    have eq := (Seeker.Pair083.reached83 _ g).symm.trans
      (Seeker.Pair083.reached83 _ (firstRun false))
    subst x
    obtain ⟨_,⟨run,_⟩,_⟩ := k
    exact run homeAnswers.2

theorem earlyCompare (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : Bool) :
    Executes step (localWord true) (launch s) localEnd ∧
    (∀ p, src p → servedAt C hr p localEnd) ∧
    (∀ ε, Seeker.Price086.bill86 ε (localWord true) = 6 * ε) ∧
    (InClass C gTwo (launch s) ⟨gTwo,localWord true⟩ ↔ 6 ≤ cap C gTwo) ∧
    ¬ InClass C gTwo (launch s) ⟨gTwo,localWord false⟩ ∧
    (∀ {g : Ctx} (u : Word Fr gTwo g), InClass C gTwo (launch s) ⟨g,(localWord true).append u⟩ ↔
      (∃ y, Executes step u localEnd y) ∧ calibration gTwo (otherKeys ∪ charge u) ≤ cap C gTwo) := by
  have e := (exactOriginal C hc hr s).2.1.1
  have go : Executes step (localWord true) (launch s) localEnd :=
    (executes_append step _ _ _ _).mpr ⟨_,before true e,homeCheck.1⟩
  have k : charge homeAsk = {extra site} := by
    rw [homeAsk,charge_append,free.1,Finset.empty_union]
    simp [Word.single,writer,charge,keptByFragments,keptFrag,TiedGrid.kf,inlE,extra,pairKey]
  have h : charge (localWord true) = otherKeys := by
    have a : extra site ∈ otherKeys := by
      simp [otherKeys,fiveKeys,show keys = resource gTwo (pKeepTwo site).val from rfl,
        ServingMotion.original_records,extra,pairKey,inlE]
    rw [localWord,charge_append,preCost,k,Finset.union_singleton,Finset.insert_eq_of_mem a]
  obtain ⟨_,_,u,v,f⟩ := paidOther C _ _ _ go h
  refine ⟨go,fun p z => (allThree C hr (madePairF site false (left (field true))) p z).2.1,
    u,v,?_,f⟩
  intro bad
  obtain ⟨⟨y,q⟩,_⟩ := (Seeker.Close124.fitsAfter C _ (before false e) homeAsk).mp bad
  exact homeCheck.2 y q

end Seeker.Shared202
