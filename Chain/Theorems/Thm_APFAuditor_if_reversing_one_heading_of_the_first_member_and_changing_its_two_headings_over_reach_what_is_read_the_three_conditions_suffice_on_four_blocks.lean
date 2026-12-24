/-
name: APFAuditor_if_reversing_one_heading_of_the_first_member_and_changing_its_two_headings_over_reach_what_is_read_the_three_conditions_suffice_on_four_blocks
title: If reversing one heading of the first member and changing its two headings over reach what is read, the three conditions suffice on four blocks
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 297, on builder 633, Closet 7ded3dea7, auditor/297/check294, 22 December 2026; research, carried under record 196. Definitions are placed apart from theorems. No statement is
 changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. diagonal: with the three conditions, the third in either form, and the sign of the first member's second heading, one diagonal block meets `TwoHold`.
 2. allBlocks: if changing over the first member's two headings also keeps equal readings equal, a knock of either is one and the same change on every joint of four blocks.
 3. byProfile: what a knock of the first does is fixed by what is read, if equal readings give one profile and the knock with its comparison is one fixed test on it. Both are premises.
 4. fixedControl, meets, values, noRename: the reading M meets the three conditions in this form too, and the difference of its two turns is not undone by renaming rings or by one common change of coordinates.
note: The two operations are of one member, apart from changing the members over. Their source is left open here. One variable of a proof, a bare capital letter, is renamed. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_OneRawBlockPutAmongFourAndWhatAKnockOfTheFirstDoesFixedByWhatIsRead
import Theorems.Thm_APFAuditor_with_two_headings_on_each_side_the_three_conditions_can_all_be_met_and_the_turns_of_the_two_differ_and_changing_one_members_headings_over_is_what_fails
import Theorems.Thm_APFBuilder_the_third_of_those_conditions_asks_no_more_than_that_what_a_knock_of_the_first_does_is_fixed_by_what_they_hold_and_two_by_themselves_shut_out_nothing
import Definitions.Def_APFAuditor_FourRawBlocksOfTwoMembersWithTwoHeadingsEachAndAReadingThatMeetsTheThreeConditions
import Definitions.Def_APFBuilder_WhatAKnockOfTheFirstDoesIsFixedByWhatTheyHoldAndTwoByThemselves

set_option autoImplicit false

namespace APFAuditor.Four297

open APFSib.NothingMoreThanPairs APFSib.WaysToHoldTogether

variable {W : Type*} [AddCommGroup W] {K : W →+ W} {J : Blocks →+ W}

/-- The two bindings for a profile argument. For a common deterministic trial,
the terminal comparison must be a fact of the initial complete profile. -/
theorem byProfile {T : Type*} (profile : Blocks → T)
    (complete : ∀ A B, J A = J B → profile A = profile B)
    (sameTrial : ∀ A B, profile A = profile B → J (left A) = J (left B)) :
    fixedFirst J := fun A B e => sameTrial A B (complete A B e)

theorem fixedControl : fixedFirst M ∧ ¬ ∀ X, M (left X) = M (right X) := by
  obtain ⟨P,_,p⟩ := separate.1
  exact ⟨fun A B e => by rw [p,p,e],fun h => fails (h sample)⟩

theorem meets : Test K4 M :=
  ⟨passes.more,passes.swap,Or.inr fixedControl.1⟩

/-- Negate the lower row, add, exchange the occupants and repeat.
This projects to a single diagonal block up to an integer multiple. -/
theorem diagonal (turned : ∀ w, K (K w) = -w)
    (free : ∀ (n : ℤ) (w : W), n ≠ 0 → n • w = 0 → w = 0)
    (h : Test K J) (hs : reaches K J sign) : TwoHold K (J.comp put) := by
  obtain ⟨P,hP,p⟩ := h.swap
  obtain ⟨S,hS,s⟩ := hs
  have cross (A : Joint) : across (put A) = put (over A) := rfl
  have stays (A : Joint) : S (J (put A)) = J (put A) := by
    rw [← s]
    simp [sign,put]
  have lift : ∀ A, ∃ n : ℤ, n ≠ 0 ∧ ∃ B, (J.comp put) B = n • K ((J.comp put) A) := by
    intro A
    obtain ⟨n,hn,B,hB⟩ := h.more (put (over A))
    have e (D : Blocks) (C : Joint) (m : ℤ) (hd : J D = m • K (J (put C))) :
        J (D + sign D) = (2*m) • K (J (put C)) := by
      rw [map_add,s,hd,map_zsmul,hS,stays,mul_smul,two_smul]
    let Y := across (B + sign B)
    have hy : J Y = (2*n) • K (J (put A)) := by
      dsimp only [Y]
      rw [p, e B (over A) n hB, map_zsmul, hP, ← p, cross]
      rfl
    have fin : Y + sign Y = put (Y.1.1 + Y.1.1) := by
      ext i j <;> simp [Y,sign,across,put,over]
    refine ⟨2*(2*n),by omega,Y.1.1 + Y.1.1,?_⟩
    exact (congrArg J fin.symm).trans (e Y A (2*n) hy)
  have sw : ∃ D : W →+ W, Hold K D ∧ ∀ A, (J.comp put) (over A) = D ((J.comp put) A) :=
    ⟨P,hP,fun A => (congrArg J (cross A).symm).trans (p (put A))⟩
  refine ⟨lift,sw,?_⟩
  rcases h.third with ⟨Q,hQ,q⟩ | fixed
  · refine ⟨Q,hQ,fun A => ?_⟩
    have eq : together (put A) = put (both A) := by
      change ((both A,both 0),(both 0,both 0)) = ((both A,0),(0,0))
      rw [show both 0 = 0 by decide]
    exact (congrArg J eq.symm).trans (q (put A))
  · apply (APFBuilder.TwoAndB01.the_third_asks_no_more turned free lift sw).mpr
    intro A B e
    have a (X : Joint) : left (put X) = put (turnFirst X) := by
      change ((turnFirst X,turnFirst 0),(turnFirst 0,turnFirst 0)) = ((turnFirst X,0),(0,0))
      rw [show turnFirst 0 = 0 by decide]
    have eq := fixed (put A) (put B) e
    rw [a,a] at eq
    exact eq

/-- Reindexing need only preserve equality of delivered readings.
There is no assumption of a common turn of the two members. -/
theorem allBlocks (turned : ∀ w, K (K w) = -w)
    (free : ∀ (n : ℤ) (w : W), n ≠ 0 → n • w = 0 → w = 0)
    (h : Test K J) (hs : reaches K J sign)
    (change : ∀ A B, J A = J B → J (reindex A) = J (reindex B)) (X : Blocks) :
    J (left X) = J (right X) := by
  obtain ⟨P,_,p⟩ := h.swap
  have a (A : Joint) : J ((turnFirst A,0),(0,0)) = J ((turnSecond A,0),(0,0)) :=
    a_turn_of_either turned free (diagonal turned free h hs) A
  have c (A : Joint) : J ((0,0),(turnFirst A,0)) = J ((0,0),(turnSecond A,0)) :=
    change _ _ (a A)
  have b (A : Joint) : J ((0,turnFirst A),(0,0)) = J ((0,turnSecond A),(0,0)) := by
    have eq := congrArg P (c (over A)).symm
    rw [← p,← p] at eq
    have f : over (turnSecond (over A)) = turnFirst A := by
      funext i j
      fin_cases i <;> fin_cases j <;> rfl
    have g : over (turnFirst (over A)) = turnSecond A := by
      funext i j
      fin_cases i <;> fin_cases j <;> rfl
    change J ((0,over (turnSecond (over A))),(0,0)) = J ((0,over (turnFirst (over A))),(0,0)) at eq
    rw [f,g] at eq
    exact eq
  have d (A : Joint) : J ((0,0),(0,turnFirst A)) = J ((0,0),(0,turnSecond A)) :=
    change _ _ (b A)
  have parts (R S T Un : Joint) : J ((R,S),(T,Un)) = J ((R,0),(0,0)) +
      J ((0,S),(0,0)) + J ((0,0),(T,0)) + J ((0,0),(0,Un)) := by
    rw [← map_add,← map_add,← map_add]
    simp
  dsimp only [left,right,mapBlocks]
  rw [parts,a,b,c,d,← parts]

theorem values :
    M (left witness) = (((-2,0),(2,0)),((2,0),(-2,0))) ∧
    M (right witness) = (((-2,0),(-2,0)),((-2,0),(-2,0))) := by decide

/-- Even an arbitrary common change of coordinates after renaming cannot
turn a constant four-entry output into the mixed one. -/
theorem noRename :
    ¬ ∃ (p : Bool × Bool → Bool × Bool) (g : Z → Z),
      ∀ t, atRing (M (left witness)) t = g (atRing (M (right witness)) (p t)) := by
  have same : ∀ t, atRing (M (right witness)) t = (-2,0) := by decide
  have diff : atRing (M (left witness)) (false,false) ≠
      atRing (M (left witness)) (false,true) := by decide
  rintro ⟨p,g,e⟩
  exact diff (by rw [e,e,same,same])

end APFAuditor.Four297
