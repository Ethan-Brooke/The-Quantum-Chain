/-
APF Foundation Ledger — tree candidate, 2026-12-10
name: APFSeeker_a_total_zero_key_word_on_the_original_grid_descends_to_continuation_readings
title: A total zero-charge physical grid word descends to continuation readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original whole-word admission, original grid fragments, Sib 325 item 3.
status: On the stated original grid domain and resource account.
statement: For each original typed suffix the complete charge and the actual run agree after this prefix, giving the descended reading and both original tick instances.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheContextAccountOfAnOriginalGridWord
import Theorems.Thm_APFSeeker_the_compact_097_certificate_held_two_member_families_on_the_canonical_domain_their_retained_finish_and_the_two_family_ends
import Theorems.Thm_APFSeeker_trial_091_six_ticks_at_no_added_address_the_home_reading_that_opens_the_writer_the_named_return_and_the_suppliers_they_use

set_option autoImplicit false
open APFPaper1.Continuation APFOne APFOne.OccupiedFlight APFPaper6
open Seeker.Lineage091 (flightWord91 move91 lapRuns91)

namespace Seeker.Descent098

/-- Changing only the grid clock phase preserves the address of every retained fragment. -/
theorem clockLedger {g h : Ctx} (a b : GCtx) (m : MCtx) (u : Word Fr g h) :
    ledger98 (a,m) u = ledger98 (b,m) u := by
  induction u with
  | nil => rfl
  | cons f u ih =>
    have eq : keptFrag (a,m) _ _ f = keptFrag (b,m) _ _ f := by cases f <;> rfl
    exact congrArg₂ (fun s t : Finset (Rec (a,m)) => s ∪ t) eq ih

/-- The same earlier prefix and all suffix keys remain counted when a free word is inserted. -/
theorem wholePrice98 {e f g h : Ctx} (account : Ctx) (p : Word Fr e f) (w : Word Fr f g)
    (u : Word Fr g h) (zero : ledger98 account w = ∅) :
    ledger98 account ((p.append w).append u) = ledger98 account p ∪ ledger98 account u := by
  unfold ledger98 at *
  rw [APFB06.what_a_joined_word_keeps,APFB06.what_a_joined_word_keeps,zero,Finset.union_empty]

/-- The total prefix gives the actual cut. Both accounting and execution apply to every typed suffix. -/
theorem afterFree98 (C : NNReal) {a b : GCtx} {m : MCtx} (w : Word Fr (a,m) (b,m))
    (A : St (a,m) → St (b,m)) (go : ∀ x, Executes step w x (A x))
    (zero : ledger98 (a,m) w = ∅) (x : St (a,m)) (u : WordFrom Fr (b,m)) :
    InClass C (a,m) x ⟨u.1,w.append u.2⟩ ↔ InClass C (b,m) (A x) u := by
  have bill : resource (a,m) ⟨u.1,w.append u.2⟩ = resource (b,m) u := by
    change ledger98 (a,m) (w.append u.2) = _
    unfold ledger98 at zero ⊢
    rw [APFB06.what_a_joined_word_keeps,zero,Finset.empty_union]
    exact clockLedger a b m u.2
  have bnd : calibration (a,m) (resource (a,m) ⟨u.1,w.append u.2⟩) ≤ cap C (a,m) ↔
      calibration (b,m) (resource (b,m) u) ≤ cap C (b,m) := by rw [bill]; rfl
  apply and_congr _ bnd
  constructor
  · rintro ⟨z,r⟩
    obtain ⟨y,left,right⟩ := (executes_append step _ _ _ _).1 r
    have cut := (Seeker.Pair083.reached83 _ left).symm.trans (Seeker.Pair083.reached83 _ (go x))
    exact ⟨z,cut ▸ right⟩
  · rintro ⟨z,r⟩
    exact ⟨z,(executes_append step _ _ _ _).2 ⟨A x,go x,r⟩⟩

/-- Equal original continuation profiles remain equal after the stated total, zero-charge word. -/
theorem hwell98 (C : NNReal) {a b : GCtx} {m : MCtx} (w : Word Fr (a,m) (b,m))
    (A : St (a,m) → St (b,m)) (go : ∀ x, Executes step w x (A x)) (zero : ledger98 (a,m) w = ∅)
    {x y : St (a,m)} (same : InClass C (a,m) x = InClass C (a,m) y) :
    InClass C (b,m) (A x) = InClass C (b,m) (A y) := by
  funext u
  apply propext
  rw [← afterFree98 C w A go zero x u, ← afterFree98 C w A go zero y u, same]

/-- Three physical ticks give a concrete descended update on the original aligned context. -/
theorem flightHwell98 (C : NNReal) (x y : Seeker.Dispatch.Room)
    (same : InClass C gTwo x = InClass C gTwo y) :
    InClass C gTwo (move91 x) = InClass C gTwo (move91 y) :=
  hwell98 C flightWord91 move91 (fun r => (lapRuns91 r (move91 r)).1.mpr rfl) (lapRuns91 x x).2 same

end Seeker.Descent098
