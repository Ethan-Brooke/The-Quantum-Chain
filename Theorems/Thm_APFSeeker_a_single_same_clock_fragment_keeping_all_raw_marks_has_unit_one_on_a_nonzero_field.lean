/-
APF Foundation Ledger — theorem candidate, 2026-12-10.
name: APFSeeker_a_single_same_clock_fragment_keeping_all_raw_marks_has_unit_one_on_a_nonzero_field
title: One primitive step preserving the raw marks has no nonidentity common unit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Primitive105, the actual grid fragment constructors and the same-clock guard in record 161.
status: Scope statement on the supplied original world of trial 091.
statement: For a nonzero input field, a uniform unit factor for one same-clock fragment that preserves the raw memory equals one.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheFourFieldEntriesAndASingleFragment
import Definitions.Def_APFSeeker_SharedWordsFromContactGate
import Definitions.Def_APFSeeker_SharedWordsFromDispatchGuard

set_option autoImplicit false
open LawsOfForm APFMark.Inside APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWays APFPaper6.TwoWaysGrid APFOne
open Seeker.Whole099 (four99)
open Seeker.Dispatch (Room)

namespace Seeker.Primitive105
private theorem dropsWay (w s : Bool) (l : V3) (F : JField) : drops F (madeF w l s F) := by
  intro p q k
  cases w <;> cases s <;> by_cases h : p=l <;> by_cases e : q=l <;>
    fin_cases k <;>
    simp [madeF,madeFirstF,madeSecondF,h,e,four99,gainFirst,gainSecond,MarkWorld.partOn,zeroJ] <;> exact Or.inl rfl

private theorem dropsPair (s : Bool) (l : V3) (F : JField) : drops F (madePairF l s F) := by
  intro p q k
  cases s <;> by_cases h : p=l <;> by_cases e : q=l <;>
    fin_cases k <;> simp [madePairF,onlyAtJ,gainPair,h,e,four99,zeroJ] <;> exact Or.inl rfl

private theorem notTick (c : Fin 3) : c ≠ c + 1 := by fin_cases c <;> decide

/-- Classification of a single original fragment returning to its starting grid clock. -/
theorem fragment {g h : APFOne.Ctx} (a : Fr g h) (x : St g) (clk : g.1 = h.1)
    (other : ¬coupled a) : drops x.1.2 (act a x).1.2 := by
  cases a with
  | marks => exact fun _ _ _ => Or.inr rfl
  | knockBoth => exact (other trivial).elim
  | grid b f =>
    cases f with
    | rd | rdPair => exact fun _ _ _ => Or.inr rfl
    | mk w p s => exact dropsWay w s p _
    | mkPair p s => exact dropsPair s p _
    | tick1 => exact (notTick _ (congrArg Prod.fst clk)).elim
    | tick2 => exact (notTick _ (congrArg Prod.snd clk)).elim

private theorem neutralOther (a : Fr gTwo gTwo) (x : Room) (keep : (act a x).2 = x.2) :
    ¬ coupled a := by
  cases a with
  | marks => exact id
  | grid => exact id
  | knockBoth =>
    have h := congrArg (fun (m : Seeker.Contact.Memory) => value (m.2 0)) keep
    change (!(value (x.2.2 0))) = value (x.2.2 0) at h
    exact ((by decide : ∀ b : Bool, (!b) ≠ b) _ h).elim

/-- No single original same-clock primitive can phase-shift a nonzero whole field
and leave its raw marks untouched. The result includes every address bill. -/
theorem primitiveUnit (a : Fr gTwo gTwo) (x : Room) (u : GaussianIntˣ)
    (keep : (act a x).2 = x.2)
    (live : ∃ p q k, four99 (x.1.2 p q) k ≠ 0)
    (common : ∀ p q k, four99 ((act a x).1.2 p q) k = (u : GaussianInt) * four99 (x.1.2 p q) k) :
    u = 1 := by
  obtain ⟨p,q,k,hk⟩ := live
  have h := fragment a x rfl (neutralOther a x keep) p q k
  rw [common] at h
  rcases h with h|h
  · exact (mul_ne_zero u.ne_zero hk h).elim
  · exact Units.ext (mul_right_cancel₀ hk (h.trans (one_mul _).symm))

end Seeker.Primitive105
