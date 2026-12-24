/-
name: APFVoid_With_up_to_two_members_on_each_side_of_096_all_paid_futures_agree_just_when_the_strengthened_forms_do_and_the_advance_is_one_or_the_two_left_sides_agree_on_being_empty
title: With up to two members on each side of 096 all paid futures agree just when the strengthened forms do and the advance is one or the two left sides agree on being empty
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 054, what the 096 reference can still tell once two families are one form (Closet void/forms-096), 23 December 2026, 21:15. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 shape, size, sameLength, endpoints, oneBit, onlyPair.
note: That the reference must go by the merged form is not derived, and oriented multiplicity is not taken of any record. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_On_the_first_exchange_word_of_096_all_paid_futures_of_two_left_families_agree_just_when_their_strengthened_forms_do_and_to_ask_that_of_the_reference_picks_one_advance
import Theorems.Thm_APFVoid_With_no_advance_for_a_vacancy_one_fixed_trial_on_096_tells_an_opposite_pair_from_nothing_and_no_replies_to_the_permitted_questions_can_decide_that_trial
import Definitions.Def_APFVoid_TwoLeftFamiliesAcceptedAlikeByEveryPartnerAndAnAdvanceThatRespectsTheStrengthenedForms
import Definitions.Def_APFVoid_ATrialThatCanBeMadeAndAllTheRepliesToThePermittedQuestions

set_option autoImplicit false

noncomputable section

namespace Astra.Bit054

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W kept)

open Divide047 (point)

open JointReading096 (Family grid finalRoom measured unit)

open JointFlight096 (Slot laps)

open LiveRounds096 (three four)

open NativeGuard096 (data)

open TwoInputs096 (Phase Pair lamp)

open Banks096 (onBoth held)

open SameStop096 (Ends)

open APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFSib.K1Experiments

open APFSib.K2Readout APFSib.K1OnNRings APFSib.K1FromTheTable

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

open APFBuilder.Derived661 APFBuilder.Derived662

open APFOccupant.RingWords APFOccupant.RingWordsSpread

open APFBuilder.FamiliesAsForms LawsOfForm

open Width053 (ref sig ends)

open Exchange053 (word)

open Line096 (Try)

open Test053 (fits)

open LevelTrial096 (portsOf)

open Draw054 (draw)

open Context054 (stable)

open JointReading096 (score)

open Transfer054 (accepts)

open Width053 (blanks)

theorem shape (a : Family) (ha : a.length≤2) :
    a=[] ∨ (∃ p, a=[p]) ∨ (∃ p q, a=[p,q]) := by
  match a with
  | [] => exact .inl rfl
  | [p] => exact .inr (.inl ⟨p,rfl⟩)
  | [p,q] => exact .inr (.inr ⟨p,q,rfl⟩)
  | _::_::_::_ => simp at ha

theorem size {a b : Family} (ha : a.length≤2) (hb : b.length≤2) :
    blanks (grid 2 2 a b)+a.length*b.length=4 := by
  rcases shape a ha with rfl|⟨p,rfl⟩|⟨p,q,rfl⟩ <;>
    rcases shape b hb with rfl|⟨s,rfl⟩|⟨s,t,rfl⟩ <;> rfl

theorem sameLength {a c : Family} (ha : a.length≤2) (hc : c.length≤2)
    (h : score a [0]=score c [0]) (vac : a=[] ↔ c=[]) : a.length=c.length := by
  rcases shape a ha with rfl|⟨p,rfl⟩|⟨p,q,rfl⟩ <;>
    rcases shape c hc with rfl|⟨s,rfl⟩|⟨s,t,rfl⟩ <;> first | rfl | simp at vac
  · have ne : ∀ p s t : Phase, score [p] [0] ≠ score [s,t] [0] := by decide +kernel
    exact (ne p s t h).elim
  · have ne : ∀ p q s : Phase, score [p,q] [0] ≠ score [s] [0] := by decide +kernel
    exact (ne p q s h).elim

theorem endpoints {a b c : Family} {u v : List Try} (ha : a.length≤2) (hb : b.length≤2)
    (hc : c.length≤2) (e : fits a b u) (p : fits c b v) (k : ℕ) :
    point 2 (word k a b u)=point 2 (word k c b v) ↔
      score a b=score c b ∧ (k=1 ∨ blanks (grid 2 2 a b)=blanks (grid 2 2 c b)) := by
  have x := ends ha hb e k
  have y := ends hc hb p k
  have l := (Width053.fixed ha hb e k).2.2.1
  have r := (Width053.fixed hc hb p k).2.2.1
  rw [(Width053.readout x).1] at l
  rw [(Width053.readout y).1] at r
  rw [Width053.sameFour x y, Width053.value, Width053.value,
    ←JointReading096.pairs 2 four.ge 2 2 a b,←JointReading096.pairs 2 four.ge 2 2 c b]
  refine ⟨fun h => ⟨h.2,?_⟩,fun h => ⟨?_,h.1⟩⟩
  · have z : ((k:ℤ)-1)*((blanks (grid 2 2 a b):ℤ)-blanks (grid 2 2 c b))=0 := by
      zify at l r
      have m := h.1
      zify at m
      linarith
    rcases mul_eq_zero.mp z with j|j <;> omega
  · rcases h.2 with rfl|s
    · omega
    · rw [s] at l
      omega

theorem oneBit (T : Outs 1 → List (Hold 1)) (hT : ∀ o, Tests (T o) o)
    {a c : Family} (ha : a.length≤2) (hc : c.length≤2) (k : ℕ) :
    accepts k a c ↔ stable T (draw a) (draw c) ∧ (k=1 ∨ (a=[] ↔ c=[])) := by
  rw [Context054.precise T hT]
  constructor
  · intro h
    have q (i : Phase) : score a [i]=score c [i] ∧
        (k=1 ∨ blanks (grid 2 2 a [i])=blanks (grid 2 2 c [i])) := by
      obtain ⟨u,e⟩ := Test053.existsOrder a [i]
      obtain ⟨v,p⟩ := Test053.existsOrder c [i]
      have hb : [i].length≤2 := by simp
      exact (endpoints ha hb hc e p k).mp (h [i] hb u v e p 2)
    refine ⟨(Partner054.two a c).mp ⟨(q 0).1,(q 1).1⟩,?_⟩
    rcases (q 0).2 with s|s
    · exact .inl s
    · have x := size ha (by decide : ([0] : Family).length≤2)
      have y := size hc (by decide : ([0] : Family).length≤2)
      simp only [List.length_cons,List.length_nil] at x y
      right
      rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff]
      omega
  · rintro ⟨eq,vac⟩ b hb u v e p C
    have f := (Partner054.any a c).mpr eq
    have z : point 2 (word k a b u)=point 2 (word k c b v) := by
      apply (endpoints ha hb hc e p k).mpr
      refine ⟨f b,vac.imp_right fun h => ?_⟩
      have x := size ha hb
      rw [sameLength ha hc (f [0]) h] at x
      have y := size hc hb
      omega
    have x := ends ha hb e k
    have y := ends hc hb p k
    have r := (JointReading096.erased 2 four.ge _ _).mpr ((Width053.sameFour x y).mp z)
    exact (Divide047.paid _ _ _).mpr (fun w => SameStop096.same x y r C w)

theorem onlyPair (T : Outs 1 → List (Hold 1)) (hT : ∀ o, Tests (T o) o)
    {a : Family} (ha : a.length≤2) (ne : a ≠ []) :
    stable T (draw a) (draw []) ↔ ∃ p : Phase, a=[p,p+2] := by
  refine ⟨fun f => ?_,?_⟩
  · have m := (Context054.precise T hT _ _).mp f
    have z := (Partner054.two a []).mpr m
    rcases shape a ha with h|⟨p,rfl⟩|⟨p,q,rfl⟩
    · exact (ne h).elim
    · have no : ∀ p : Phase, score [p] [0] ≠ score [] [0] := by decide +kernel
      exact (no p z.1).elim
    · have inv : ∀ p q : Phase,
          (score [p,q] [0]=score [] [0] ∧ score [p,q] [1]=score [] [1]) → q=p+2 := by
        decide +kernel
      exact ⟨p,by rw [inv p q z]⟩
  · rintro ⟨p,rfl⟩
    exact Transfer054.cancelled T hT p

end Astra.Bit054
