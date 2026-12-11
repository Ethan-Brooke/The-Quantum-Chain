/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_a_repeated_programs_stopped_paths_have_a_form_that_may_name_their_tags_and_the_turns_over_a_list_of_rounds_multiply_round_by_round
title: A repeated program's stopped paths have a form that may name their tags; and the turns over a list of
 rounds multiply round by round
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 10:54 Pacific: "proceed", to this seat's line on the repeated round with the turns
 of all its rounds named. This pass's Def. Row 237 (repM, rep_maps, whose proof the first theorem follows); row
 242 (tagTurnU, tagTurnV).
status: PROVED, for all instruments and every rule of meeting. It asks nothing of any world.
statement: in words.
 1. (rep_maps_tagged) R is a program with paths mR, stop and bad two kinds of tag, Inv a condition every path of
    R keeps, and P a form a map may have beside a list of tags. If a stopping round that is not bad has the form
    P beside its own tag, and a round that neither stops nor is bad, set before a list and a map of the form P,
    gives the form P beside the longer list, then every path of the repeated program that stopped with no bad
    round has the form P beside the tags of its rounds.
 2. (listTurnU_single, listTurnV_single, listTurnU_cons, listTurnV_cons) The turns over one round are that
    round's; over a longer list they are the first round's times the rest's.
 3. (tagTurnU_none, tagTurnV_not_gate) Where a try is told nothing the first number's turn is one; where a path
    has not both meetings the second number's turn is one.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheTurnsOfTheTwoNumbersOverAListOfRoundsTheProductsOfTheRoundsTurns
import Theorems.Thm_APFSib_a_program_repeated_until_its_tag_stops_has_the_paths_its_rounds_build_and_where_each_round_stops_with_share_p_the_stopped_paths_keep_all_but_one_less_p_to_the_number_of_rounds
import Theorems.Thm_APFSib_the_round_that_tells_has_the_rounds_paths_with_fuller_tags_and_a_path_told_its_column_is_CZ_or_a_turn_after_the_turns_read_from_what_it_is_told

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg APFSib.OneTry
  APFSib.TryPaths APFSib.TryPathsThm APFSib.Repeat APFSib.RepeatThm APFSib.TellRound APFSib.TellRepeat

namespace APFSib.TellRepeatThm

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

variable {S : Type}

/-- **What a stopped path's map is, beside the tags of its rounds.** -/
theorem rep_maps_tagged {T : Type} (stop bad : T → Bool)
    (mR : (Fin 4 → S) → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) (Inv : (Fin 4 → S) → Prop)
    (hkeep : ∀ e, Inv e → ∀ x ∈ mR e, Inv x.2.1) (P : List T → Matrix W4 W4 ℂ → Prop)
    (hst : ∀ e, Inv e → ∀ x ∈ mR e, stop x.1 = true → bad x.1 = false → P [x.1] x.2.2)
    (hgo : ∀ e, Inv e → ∀ x ∈ mR e, stop x.1 = false → bad x.1 = false →
      ∀ (l : List T) (M : Matrix W4 W4 ℂ), P l M → P (x.1 :: l) (M * x.2.2)) :
    ∀ (N : ℕ) (s : Fin 4 → S), Inv s → ∀ y ∈ repM stop mR N s, y.1.any stop = true → y.1.any bad = false →
      P y.1 y.2.2 := by
  intro N
  induction N with
  | zero =>
    intro s _ y hy h1 _
    have hy' : y ∈ ({([], s, 1)} : Multiset (List T × (Fin 4 → S) × Matrix W4 W4 ℂ)) := hy
    rw [Multiset.mem_singleton] at hy'
    rw [hy'] at h1
    exact absurd h1 (by simp)
  | succ N ih =>
    intro s hs y hy h1 h2
    have hy' : y ∈ (mR s).bind fun x =>
        (if stop x.1 = true then ({([x.1], x.2.1, 1)} : Multiset (List T × (Fin 4 → S) × Matrix W4 W4 ℂ))
          else (repM stop mR N x.2.1).bind fun z =>
            ({(x.1 :: z.1, z.2.1, 1)} : Multiset (List T × (Fin 4 → S) × Matrix W4 W4 ℂ)).map
              (after z.2.2)).map (after x.2.2) := hy
    obtain ⟨x, hx, hyx⟩ := Multiset.mem_bind.mp hy'
    obtain ⟨y1, hy1, rfl⟩ := Multiset.mem_map.mp hyx
    have h1' : y1.1.any stop = true := h1
    have h2' : y1.1.any bad = false := h2
    show P y1.1 (y1.2.2 * x.2.2)
    by_cases hst' : stop x.1 = true
    · rw [if_pos hst', Multiset.mem_singleton] at hy1
      rw [hy1] at h2'
      rw [hy1]
      show P [x.1] (1 * x.2.2)
      rw [Matrix.one_mul]
      exact hst s hs x hx hst' (by simpa using h2')
    · rw [if_neg hst'] at hy1
      obtain ⟨z, hz, hy1z⟩ := Multiset.mem_bind.mp hy1
      obtain ⟨y2, hy2, rfl⟩ := Multiset.mem_map.mp hy1z
      rw [Multiset.mem_singleton] at hy2
      have h1'' : (x.1 :: z.1).any stop = true := by rw [hy2] at h1'; exact h1'
      have h2'' : (x.1 :: z.1).any bad = false := by rw [hy2] at h2'; exact h2'
      have hsf : stop x.1 = false := Bool.eq_false_iff.mpr hst'
      rw [List.any_cons, hsf, Bool.false_or] at h1''
      rw [List.any_cons, Bool.or_eq_false_iff] at h2''
      have hP := hgo s hs x hx hsf h2''.1 z.1 z.2.2 (ih x.2.1 (hkeep s hs x hx) z hz h1'' h2''.2)
      show P (after z.2.2 y2).1 ((after z.2.2 y2).2.2 * x.2.2)
      rw [hy2]
      show P (x.1 :: z.1) (1 * z.2.2 * x.2.2)
      rw [Matrix.one_mul]
      exact hP

/-! ## The turns over a list of rounds -/

theorem listTurnU_single (t : Option M2' × TryTag) : listTurnU [t] = tagTurnU t := by
  funext a
  simp [listTurnU]

theorem listTurnV_single (t : Option M2' × TryTag) : listTurnV [t] = tagTurnV t := by
  funext a
  simp [listTurnV]

theorem listTurnU_cons (t : Option M2' × TryTag) (l : List (Option M2' × TryTag)) (a : Fin 2) :
    listTurnU (t :: l) a = tagTurnU t a * listTurnU l a := by
  simp [listTurnU]

theorem listTurnV_cons (t : Option M2' × TryTag) (l : List (Option M2' × TryTag)) (a : Fin 2) :
    listTurnV (t :: l) a = tagTurnV t a * listTurnV l a := by
  simp [listTurnV]

theorem tagTurnU_none (o : Option M2') : tagTurnU (o, TryTag.none) = fun _ => 1 := by
  cases o <;> rfl

theorem tagTurnV_not_gate (t : Option M2' × TryTag) (h : isGate t.2 = false) : tagTurnV t = fun _ => 1 := by
  obtain ⟨o, tg⟩ := t
  cases o <;> cases tg <;> first | rfl | (simp [isGate] at h)

end APFSib.TellRepeatThm
