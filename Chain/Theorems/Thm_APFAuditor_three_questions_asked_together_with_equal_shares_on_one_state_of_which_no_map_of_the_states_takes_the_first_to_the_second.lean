/-
name: APFAuditor_three_questions_asked_together_with_equal_shares_on_one_state_of_which_no_map_of_the_states_takes_the_first_to_the_second
title: Three questions asked together with equal shares on one state, of which no map of the states takes the first to the second
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 292, checks on the closing theorem and on equal shares, Closet 994fea0da, auditor/292/check, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 noSwap: for two rings, three questions asked together, each with the share one third on one family of preparations. The second has one third on every state. The first has two
 thirds on one state and nought on another. So no map of the states carries the first question's shares to the second's.
note: Equal shares on one state do not make the two questions symmetric. A symmetry of finer records on one prepared trial is left open (Auditor 292). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Theorems.Thm_APFAuditor_on_two_axes_pooled_a_question_of_share_one_half_may_have_the_number_one_or_nought_under_the_four_conditions_of_chances

set_option autoImplicit false

namespace APFAuditor.Exchange292

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

open APFSib.ClosingOnTheOccupant APFAuditor.Mix292

variable (eps : ℝ) (heps : 0 < eps) (T : Outs 2 → List (Hold 2)) (hT : ∀ o, Tests (T o) o)

include heps hT in
theorem split (q : Question eps T) :
    ∃ (L : ℕ) (X Y : Event 2), 1 ≤ L ∧ ∀ F : Kept 2,
      share eps T 1 L X F.1 = ans eps T F q ∧
      share eps T 1 L X F.1 + share eps T 1 L Y F.1 = 1 := by
  let A := backOf q.N q.L q.E
  have a : A.PosSemidef := backOf_pos _ _ _
  have b : (1-A).PosSemidef := (the_bills_say eps heps T hT _ _ q.hN q.hL q.E).1.1 q.most
  have r : Rational A := effects_are_rational _ _ _
  obtain ⟨L,E,hl,all,eq⟩ := every_rational_measurement_is_asked eps heps T hT 2 ![A,1-A]
    (fun o => by fin_cases o; exacts [a,b]) (fun o => by fin_cases o; exacts [r,Rational.one.sub r])
    (by simp [Fin.sum_univ_two])
  refine ⟨L,E 0,E 1,hl,fun F => ⟨?_,by simpa only [Fin.sum_univ_two] using all F⟩⟩
  have x : backOf 1 L (E 0) = backOf q.N q.L q.E := eq 0
  rw [ans, (the_share_is_a_trace eps heps T hT _ _ le_rfl hl _ F).1,
    (the_share_is_a_trace eps heps T hT _ _ q.hN q.hL _ F).1, x]

theorem twice (L : ℕ) (X Y : Event 2) (F : Kept 2) :
    share eps T 3 L (X ++ Y) F.1 = (share eps T 1 L X F.1 + share eps T 1 L Y F.1) / 3 := by
  simp only [share, List.map_append, List.sum_append, Nat.cast_one, Nat.cast_ofNat, one_mul]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

/-- Three answers asked together. All three tie on one single family.
    The middle answer is constant on every state. The first one varies even on single families. -/
theorem noSwap :
    ∃ (M : Asked eps T) (i j : Fin M.k) (P Q R : Prep 2),
      let a := part eps heps T hT M i
      let b := part eps heps T hT M j
      M.k = 3 ∧ ans eps T (alone R) a = 1/3 ∧
      (∀ G : Kept 2, ans eps T G b = 1/3) ∧
      ans eps T (alone P) a = 2/3 ∧ ans eps T (alone Q) a = 0 ∧
      ¬ ∃ u : Kept 2 → Kept 2, ∀ G, ans eps T G a = ans eps T (u G) b := by
  obtain ⟨_,q,_,_,_,_,_,_,_,P,Q,R,hP,hQ,hR⟩ := APFAuditor.Pair292.witness eps heps T hT
  obtain ⟨L,X,Y,hl,h⟩ := split eps heps T hT q
  let E : Fin 3 → Event 2 := ![X ++ X,X ++ Y,Y ++ Y]
  have cal : ∀ F : Kept 2, ∑ o, share eps T 3 L (E o) F.1 = 1 := by
    intro F
    rw [Fin.sum_univ_three]
    change share eps T 3 L (X ++ X) F.1 + share eps T 3 L (X ++ Y) F.1 + share eps T 3 L (Y ++ Y) F.1 = 1
    rw [twice,twice,twice]
    linarith [(h F).2]
  let M : Asked eps T := ⟨3,3,L,E,by decide,hl,cal⟩
  have middle (G : Kept 2) : share eps T 3 L (X ++ Y) G.1 = 1/3 := by rw [twice,(h G).2]
  have left (G : Kept 2) : share eps T 3 L (X ++ X) G.1 = (ans eps T G q + ans eps T G q)/3 := by
    rw [twice,(h G).1]
  have hi : share eps T 3 L (X ++ X) (alone P).1 = 2/3 := by rw [left,hP]; norm_num
  refine ⟨M,(0 : Fin 3),(1 : Fin 3),P,Q,R,rfl,?_,middle,hi,?_,?_⟩
  · change share eps T 3 L (X ++ X) (alone R).1 = 1/3
    rw [left,hR]; norm_num
  · change share eps T 3 L (X ++ X) (alone Q).1 = 0
    rw [left,hQ]; norm_num
  · rintro ⟨u,hu⟩
    have bad : (2:ℝ)/3 = 1/3 := hi.symm.trans ((hu (alone P)).trans (middle _))
    norm_num at bad

end APFAuditor.Exchange292
