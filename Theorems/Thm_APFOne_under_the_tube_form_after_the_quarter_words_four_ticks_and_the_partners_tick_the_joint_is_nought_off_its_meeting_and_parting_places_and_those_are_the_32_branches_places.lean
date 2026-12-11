/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 298, 2026-11-29; not gated, not reviewed)
name: APFOne_under_the_tube_form_after_the_quarter_words_four_ticks_and_the_partners_tick_the_joint_is_nought_off_its_meeting_and_parting_places_and_those_are_the_32_branches_places
title: Under the tube form, at every place, after the quarter word's four ticks the joint is nought off its meeting and
 parting places, after the partner's tick it is nought off the two places beside the partner's, and those places are
 the 32 branches' places
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 14:47 Pacific: "Okay, let's continue." Sib's MSG_244 (14:35): "You
 take the 32 as all the branches". Sib's call-67 file (row 144: tick_zero; four_reach and quarter_joint_off, the
 template, typed at the origin from context 0) and her one-world file (runFirst_columns, swapJ_swapJ). Pass 297's Def
 (qwBranch, qwFourSecond, qwMeetSecond) and its move file (qwFourSecond_swap, qwMeetSecond_swap). This pass's Def.
status: Theorems about the quarter-turn one world as filed, under the tube form. Nothing is derived from the inputs.
statement: in words.
 1. (tick_supp, four_nought) A tick leaves nought at every place neither of whose two neighbours along its axis is in
    a field's support; so from a field nought off one place P (and off nothing when a given condition fails), the
    four ticks from context c leave nought off P plus the meeting and parting offsets.
 2. (qwFour_nought) At every place P, for every mark, number on the carrier and number on the partner: after the
    mark and the carrier's four ticks, the joint is nought unless the partner is at P and the carrier at P plus a
    meeting or parting offset.
 3. (behind_eq, ahead_eq, qwMeet_nought) After the partner's tick along c + 2, the joint is nought unless the partner
    is one step ahead of P or behind it, and the carrier at P plus a meeting or parting offset.
 4. (qwFourSecond_nought, qwMeetSecond_nought) With the second way carrying, the same with the ways' places
    exchanged.
 5. (qw_part_miss, qw_meet_succ) For each side of the mark: at each parting offset, a miss of the 32 has its carrier
    there; at each meeting offset, two successes do, with the partner one step ahead along c + 2 in one and behind
    in the other.
note: The template is Sib's; here it holds at every place, from every context, through the tube form's links, with any
 numbers on the two ways. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed,
 or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheQuarterWordsMeetingAndPartingPlacesFromEachContextAsOffsetsFromThePartnersPlace
import Theorems.Thm_APFOne_the_quarter_words_maps_moved_by_an_even_step_with_the_partners_coin_turned_are_each_turned_by_a_unit_and_with_the_second_way_carrying_they_are_the_same
import Theorems.Thm_APFSib_in_the_one_world_the_quarter_word_every_branch_four_ticks_from_each_side_meet_at_four_places_and_part_at_eight_so_half_turn_and_half_leave_the_number_on_the_second_way

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.QuarterWord APFOne.QuarterRaw

namespace APFOne.QuarterAll

/-! ## 1. Where the ticks reach -/

theorem tick_supp (k : Fin 3) (l : V3 → ZMod 4) (ψ : V3 → Num4) (S : V3 → Prop)
    (h : ∀ q, ¬ S q → ψ q = ⟨0, 0, 0, 0⟩) :
    ∀ q, ¬ (S (behind k q) ∨ S (ahead k q)) → tickThrough k l ψ q = ⟨0, 0, 0, 0⟩ :=
  fun q hq => APFSib.QuarterBranches.tick_zero k l ψ q (h _ fun h' => hq (Or.inl h')) (h _ fun h' => hq (Or.inr h'))

theorem four_nought (c : Fin 3) (P : V3) (R : Prop) (ψ : V3 → Num4)
    (h : ∀ q, ¬ (q = P ∧ R) → ψ q = ⟨0, 0, 0, 0⟩) (q : V3)
    (hq : ¬ (R ∧ (qwMeetOff c (APFOne.TubeForm.vsub q P) ∨ qwPartOff c (APFOne.TubeForm.vsub q P)))) :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ((APFOne.TicksAsWords.axesFrom c 4).map
      APFOne.Mirror.OneStep.tick) ψ q = ⟨0, 0, 0, 0⟩ := by
  rcases APFSib.WorldJoin.fin3_cases c with rfl | rfl | rfl
  · rw [show APFOne.TicksAsWords.axesFrom 0 4 = [1, 2, 0, 1] from rfl]
    simp only [List.map_cons, List.map_nil, APFOne.Mirror.runThrough]
    have h1 := tick_supp 1 (APFOne.TubeForm.tubeFormLinks 1) _ _ h
    have h2 := tick_supp 2 (APFOne.TubeForm.tubeFormLinks 2) _ _ h1
    have h3 := tick_supp 0 (APFOne.TubeForm.tubeFormLinks 0) _ _ h2
    have h4 := tick_supp 1 (APFOne.TubeForm.tubeFormLinks 1) _ _ h3
    apply h4
    by_cases hR : R
    · simp only [qwMeetOff, qwPartOff, along, APFOne.TubeForm.vsub, hR, true_and] at hq
      simp [behind, ahead, V3.ext_iff, hR] at hq ⊢
      omega
    · simp [hR]
  · rw [show APFOne.TicksAsWords.axesFrom 1 4 = [2, 0, 1, 2] from rfl]
    simp only [List.map_cons, List.map_nil, APFOne.Mirror.runThrough]
    have h1 := tick_supp 2 (APFOne.TubeForm.tubeFormLinks 2) _ _ h
    have h2 := tick_supp 0 (APFOne.TubeForm.tubeFormLinks 0) _ _ h1
    have h3 := tick_supp 1 (APFOne.TubeForm.tubeFormLinks 1) _ _ h2
    have h4 := tick_supp 2 (APFOne.TubeForm.tubeFormLinks 2) _ _ h3
    apply h4
    by_cases hR : R
    · simp only [qwMeetOff, qwPartOff, along, APFOne.TubeForm.vsub, hR, true_and] at hq
      simp [behind, ahead, V3.ext_iff, hR] at hq ⊢
      omega
    · simp [hR]
  · rw [show APFOne.TicksAsWords.axesFrom 2 4 = [0, 1, 2, 0] from rfl]
    simp only [List.map_cons, List.map_nil, APFOne.Mirror.runThrough]
    have h1 := tick_supp 0 (APFOne.TubeForm.tubeFormLinks 0) _ _ h
    have h2 := tick_supp 1 (APFOne.TubeForm.tubeFormLinks 1) _ _ h1
    have h3 := tick_supp 2 (APFOne.TubeForm.tubeFormLinks 2) _ _ h2
    have h4 := tick_supp 0 (APFOne.TubeForm.tubeFormLinks 0) _ _ h3
    apply h4
    by_cases hR : R
    · simp only [qwMeetOff, qwPartOff, along, APFOne.TubeForm.vsub, hR, true_and] at hq
      simp [behind, ahead, V3.ext_iff, hR] at hq ⊢
      omega
    · simp [hR]

/-! ## 2. The joint after the four ticks and after the partner's tick -/

/-- After the mark and the carrier's four ticks, the joint is nought unless the partner is at P and the carrier at a
meeting or parting place. -/
theorem qwFour_nought (c : Fin 3) (P : V3) (u : Bool) (v w : Num4) (q1 q2 : V3)
    (h : ¬ (q2 = P ∧ (qwMeetOff c (APFOne.TubeForm.vsub q1 P) ∨ qwPartOff c (APFOne.TubeForm.vsub q1 P)))) :
    qwFour c P u v w q1 q2 = APFPaper6.TwoWaysGrid.zeroJ := by
  set Φ := APFPaper6.TwoWaysGrid.madePairF P u (APFPaper6.TwoWaysGrid.pairF (onlyAt P v) (onlyAt P w))
  have col : ∀ p', ¬ (p' = P ∧ q2 = P) → APFPaper6.TwoWaysGrid.swapJ (Φ p' q2) = APFPaper6.TwoWaysGrid.zeroJ := by
    intro p' hp
    simp only [Φ, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, if_neg hp]
    rfl
  obtain ⟨r1, r2⟩ := APFSib.OneWorldWords.runFirst_columns APFOne.TubeForm.tubeFormLinks
    (APFOne.TicksAsWords.axesFrom c 4) Φ q1 q2
  rw [four_nought c P (q2 = P) _ (fun p' hp => by rw [col p' hp]; rfl) q1 h] at r1
  rw [four_nought c P (q2 = P) _ (fun p' hp => by rw [col p' hp]; rfl) q1 h] at r2
  have e : APFPaper6.TwoWaysGrid.swapJ (qwFour c P u v w q1 q2) = APFPaper6.TwoWaysGrid.zeroJ := Prod.ext r1 r2
  rw [← APFSib.OneWorldWords.swapJ_swapJ (qwFour c P u v w q1 q2), e]
  rfl

theorem behind_eq (k : Fin 3) (q P : V3) (h : behind k q = P) : q = ahead k P := by
  fin_cases k <;> simp [behind, ahead, V3.ext_iff] at h ⊢ <;> omega

theorem ahead_eq (k : Fin 3) (q P : V3) (h : ahead k q = P) : q = behind k P := by
  fin_cases k <;> simp [behind, ahead, V3.ext_iff] at h ⊢ <;> omega

/-- After the partner's tick, the joint is nought unless the partner is one step ahead of P or behind it along
c + 2, and the carrier at a meeting or parting place. -/
theorem qwMeet_nought (c : Fin 3) (P : V3) (u : Bool) (v w : Num4) (q1 q2 : V3)
    (h : ¬ ((q2 = ahead (c + 2) P ∨ q2 = behind (c + 2) P) ∧
      (qwMeetOff c (APFOne.TubeForm.vsub q1 P) ∨ qwPartOff c (APFOne.TubeForm.vsub q1 P)))) :
    qwMeet c P u v w q1 q2 = APFPaper6.TwoWaysGrid.zeroJ := by
  have hb : qwFour c P u v w q1 (behind (c + 2) q2) = APFPaper6.TwoWaysGrid.zeroJ :=
    qwFour_nought c P u v w q1 _ (fun ⟨h1, h2⟩ => h ⟨Or.inl (behind_eq _ _ _ h1), h2⟩)
  have ha : qwFour c P u v w q1 (ahead (c + 2) q2) = APFPaper6.TwoWaysGrid.zeroJ :=
    qwFour_nought c P u v w q1 _ (fun ⟨h1, h2⟩ => h ⟨Or.inr (ahead_eq _ _ _ h1), h2⟩)
  have z1 : tickThrough (c + 2) (APFOne.TubeForm.tubeFormLinks (c + 2)) (fun q' => (qwFour c P u v w q1 q').1) q2 =
      ⟨0, 0, 0, 0⟩ :=
    APFSib.QuarterBranches.tick_zero _ _ _ _ (by show (qwFour c P u v w q1 (behind (c + 2) q2)).1 = _; rw [hb]; rfl)
      (by show (qwFour c P u v w q1 (ahead (c + 2) q2)).1 = _; rw [ha]; rfl)
  have z2 : tickThrough (c + 2) (APFOne.TubeForm.tubeFormLinks (c + 2)) (fun q' => (qwFour c P u v w q1 q').2) q2 =
      ⟨0, 0, 0, 0⟩ :=
    APFSib.QuarterBranches.tick_zero _ _ _ _ (by show (qwFour c P u v w q1 (behind (c + 2) q2)).2 = _; rw [hb]; rfl)
      (by show (qwFour c P u v w q1 (ahead (c + 2) q2)).2 = _; rw [ha]; rfl)
  show (tickThrough (c + 2) (APFOne.TubeForm.tubeFormLinks (c + 2)) (fun q' => (qwFour c P u v w q1 q').1) q2,
    tickThrough (c + 2) (APFOne.TubeForm.tubeFormLinks (c + 2)) (fun q' => (qwFour c P u v w q1 q').2) q2) = _
  rw [z1, z2]
  rfl

/-- With the second way carrying, the same, the ways' places exchanged. -/
theorem qwFourSecond_nought (c : Fin 3) (P : V3) (u : Bool) (v w : Num4) (q1 q2 : V3)
    (h : ¬ (q1 = P ∧ (qwMeetOff c (APFOne.TubeForm.vsub q2 P) ∨ qwPartOff c (APFOne.TubeForm.vsub q2 P)))) :
    qwFourSecond c P u v w q1 q2 = APFPaper6.TwoWaysGrid.zeroJ := by
  rw [APFOne.QuarterRaw.qwFourSecond_swap]
  show APFPaper6.TwoWaysGrid.swapJ (qwFour c P u v w q2 q1) = _
  rw [qwFour_nought c P u v w q2 q1 h]
  rfl

theorem qwMeetSecond_nought (c : Fin 3) (P : V3) (u : Bool) (v w : Num4) (q1 q2 : V3)
    (h : ¬ ((q1 = ahead (c + 2) P ∨ q1 = behind (c + 2) P) ∧
      (qwMeetOff c (APFOne.TubeForm.vsub q2 P) ∨ qwPartOff c (APFOne.TubeForm.vsub q2 P)))) :
    qwMeetSecond c P u v w q1 q2 = APFPaper6.TwoWaysGrid.zeroJ := by
  rw [APFOne.QuarterRaw.qwMeetSecond_swap]
  show APFPaper6.TwoWaysGrid.swapJ (qwMeet c P u v w q2 q1) = _
  rw [qwMeet_nought c P u v w q2 q1 h]
  rfl

/-! ## 3. Those places are the 32 branches' places -/

/-- At each of the eight parting places, for each side of the mark, a miss of the 32 has its carrier there. -/
theorem qw_part_miss (c : Fin 3) (u : Bool) (o : V3) (h : qwPartOff c o) :
    ∃ j : Fin 32, (qwBranch c j).1 = false ∧ (qwBranch c j).2.1 = u ∧ (qwBranch c j).2.2.1 = o := by
  obtain ⟨x, y, z⟩ := o
  rcases APFSib.WorldJoin.fin3_cases c with rfl | rfl | rfl <;> simp [qwPartOff, along] at h <;>
    obtain ⟨hx | hx, hy | hy, hz | hz⟩ := h <;> subst hx hy hz <;> cases u <;>
    first | exact ⟨16, rfl, rfl, rfl⟩ | exact ⟨17, rfl, rfl, rfl⟩ | exact ⟨18, rfl, rfl, rfl⟩ | exact ⟨19, rfl, rfl, rfl⟩ | exact ⟨20, rfl, rfl, rfl⟩ | exact ⟨21, rfl, rfl, rfl⟩ | exact ⟨22, rfl, rfl, rfl⟩ | exact ⟨23, rfl, rfl, rfl⟩ | exact ⟨24, rfl, rfl, rfl⟩ | exact ⟨25, rfl, rfl, rfl⟩ | exact ⟨26, rfl, rfl, rfl⟩ | exact ⟨27, rfl, rfl, rfl⟩ | exact ⟨28, rfl, rfl, rfl⟩ | exact ⟨29, rfl, rfl, rfl⟩ | exact ⟨30, rfl, rfl, rfl⟩ | exact ⟨31, rfl, rfl, rfl⟩

/-- At each of the four meeting places, for each side of the mark, two successes of the 32 have their carrier there,
the partner one step ahead along c + 2 in one and behind in the other. -/
theorem qw_meet_succ (c : Fin 3) (u : Bool) (o : V3) (h : qwMeetOff c o) :
    (∃ j : Fin 32, (qwBranch c j).1 = true ∧ (qwBranch c j).2.1 = u ∧ (qwBranch c j).2.2.1 = o ∧
      (qwBranch c j).2.2.2.1 = ahead (c + 2) ⟨0, 0, 0⟩) ∧
    (∃ j : Fin 32, (qwBranch c j).1 = true ∧ (qwBranch c j).2.1 = u ∧ (qwBranch c j).2.2.1 = o ∧
      (qwBranch c j).2.2.2.1 = behind (c + 2) ⟨0, 0, 0⟩) := by
  obtain ⟨x, y, z⟩ := o
  rcases APFSib.WorldJoin.fin3_cases c with rfl | rfl | rfl <;> simp [qwMeetOff, along] at h <;>
    obtain ⟨hx | hx, hy, hz | hz⟩ := h <;> subst hx hy hz <;> cases u <;>
    exact ⟨by first | exact ⟨0, rfl, rfl, rfl, rfl⟩ | exact ⟨2, rfl, rfl, rfl, rfl⟩ | exact ⟨4, rfl, rfl, rfl, rfl⟩ | exact ⟨6, rfl, rfl, rfl, rfl⟩ | exact ⟨8, rfl, rfl, rfl, rfl⟩ | exact ⟨10, rfl, rfl, rfl, rfl⟩ | exact ⟨12, rfl, rfl, rfl, rfl⟩ | exact ⟨14, rfl, rfl, rfl, rfl⟩,
      by first | exact ⟨1, rfl, rfl, rfl, rfl⟩ | exact ⟨3, rfl, rfl, rfl, rfl⟩ | exact ⟨5, rfl, rfl, rfl, rfl⟩ | exact ⟨7, rfl, rfl, rfl, rfl⟩ | exact ⟨9, rfl, rfl, rfl, rfl⟩ | exact ⟨11, rfl, rfl, rfl, rfl⟩ | exact ⟨13, rfl, rfl, rfl, rfl⟩ | exact ⟨15, rfl, rfl, rfl, rfl⟩⟩

end APFOne.QuarterAll
