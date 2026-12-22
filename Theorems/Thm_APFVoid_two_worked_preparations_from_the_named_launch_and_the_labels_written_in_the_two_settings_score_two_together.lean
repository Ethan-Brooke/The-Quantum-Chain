/-
name: APFVoid_two_worked_preparations_from_the_named_launch_and_the_labels_written_in_the_two_settings_score_two_together
title: Two worked preparations from the named launch, and the labels written in the two settings score two together
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316 with only the setting supplied, Closet 0d064b7f0, void/setting-only-316, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. examples: from either original launch, a preparation that gives the labels nought and one, and one that gives one and nought, in both settings.
 2. scored: score one where the two labels written are opposite and minus one where they are alike. After the meeting the two settings score two
    together, from every paid state.
note: Void: the two settings are two continuations of one prepared state. The named launch rests on the original paired field (pairOf), so the shared turn is not derived. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheScoreOfTheTwoLabelsActuallyWritten
import Theorems.Thm_APFVoid_each_of_the_sixteen_sign_patterns_is_reached_and_gives_its_one_pair_in_both_settings_and_a_third_test_tells_the_two_kinds_of_pair_apart

set_option autoImplicit false

namespace Astra.SettingOnly316

open APFOne APFPaper1.Continuation LawsOfForm

open Seeker.Dispatch (Room)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local)

open Seeker.Price086 (bill86)

open Astra.RawCrossed316

/-- Examples with known signs, both accessible from either named service.
    The variant is prepared before the measurement setting is chosen. -/
theorem examples (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side d : Bool) :
    let x := APFOne.FirstPairRecord.start APFOne.TicksBeforePair.site side Seeker.Pair083.named83
    ∃ (v : Local) (s : Room), paid C hr x v s ∧ ∀ r,
      let z := prepared s false true
      let u := fromCut (startWord v false true) r
      Seeker.Persistence307.paid C hr x u (finish z r) ∧ (∀ ε, bill86 ε u = 3 * ε) ∧
      ∀ m b, (value ((finish z r).2.2 (pin m b)) = true ↔ b = memberBit r m (d,!d)) ∧
        (value ((finish z r).2.2 (mirror m b)) = true ↔ b = memberBit r m (d,!d)) := by
  intro x
  obtain ⟨v,s,p,_,_,_,h⟩ := variants (RawCrossed316.namedStart C hc hr side).1 (false,d) (false,d)
  refine ⟨v,s,p,?_⟩
  intro r
  cases d <;> cases r <;> first | exact h false | exact h true

private theorem oneScore (p q a b : Bool) (ne : a ≠ b) (left : p=true ↔ true=a)
    (right : q=true ↔ true=b) : (if p=q then (-1 : Int) else 1) = 1 := by
  cases p <;> cases q <;> cases a <;> cases b <;> simp_all

theorem scored {C : NNReal} {hr : Respects C} {x s : Room} {w : Local} (p : paid C hr x w s) :
    let z := prepared s false true
    recordedScore z false + recordedScore z true = 2 := by
  intro z
  have one (r : Bool) : recordedScore z r = 1 := by
    obtain ⟨_,_,ne,h⟩ := trial p r
    obtain ⟨l,_⟩ := h false true
    obtain ⟨q,_⟩ := h true true
    cases r
    · exact oneScore _ _ _ _ ne l q
    · exact oneScore _ _ _ _ (Ne.symm ne) l q
  rw [one,one]
  decide

end Astra.SettingOnly316
