/-
name: APFVoid_a_knock_before_a_delivery_and_the_carried_knock_after_it_have_the_same_records_the_same_bill_and_every_later_run_alike
title: A knock before a delivery and the carried knock after it have the same records, the same bill and every later run alike
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, a knock carried through a delivery on held rings, Closet 7fda253ba, void/knock-through-delivery, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. sameBill: with any later word the two histories keep the same records.
 2. sameFuture: if the word runs with the knock and without it, then every later word is allowed after both histories or after neither, at any capacity.
note: The premise is that both histories run. When they do is earlyExactly, of the same packet. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Theorems.Thm_APFVoid_a_knock_before_a_delivery_is_the_same_knock_after_it_on_the_rings_where_it_has_come_and_both_ends_read_alike
import Definitions.Def_APFVoid_AKnockOfASetOfRingsWhereAWordCarriesItAndARoomWhoseDrawnReadingsAreMarked

set_option autoImplicit false

namespace Astra.DeliveredKnock

open APFPaper1.Continuation APFSib.MobiusOccupant.ContextHoldReach

open APFBuilder.K1OnHeldRings APFSib.HeldRingWorld APFBuilder.OccupantRebuilt

private theorem replay (m : Made) {g h : ℕ} (u : Word Fr g h) {a b : StM m g}
    (same : seen m a = seen m b) {x : StM m h} (ex : Executes (stepM m) u a x) :
    ∃ y, Executes (stepM m) u b y ∧ seen m x = seen m y := by
  induction u with
  | nil => cases ex; exact ⟨b,rfl,same⟩
  | cons f tail ih =>
    obtain ⟨a',one,more⟩ := ex
    have so : m.outs _ a.1 = m.outs _ b.1 := congrArg Prod.fst same
    have sb : a.2 = b.2 := congrArg (fun z : APFSib.HeldRingWorld.St _ => z.2) same
    cases f with
    | hold t =>
      obtain ⟨rfl,guard⟩ := one
      let z := (m.act _ t b.1,b.2)
      have eq : m.outs _ (m.act _ t a.1) = m.outs _ (m.act _ t b.1) := by rw [m.acts,m.acts,so]
      have run : stepM m _ _ (.hold t) b z := by
        refine ⟨rfl,?_⟩
        intro i hi
        change readAgainst (m.outs _ (m.act _ t b.1)) i = readAgainst (m.outs _ b.1) i
        rw [← eq,← so]
        exact guard i (sb ▸ hi)
      obtain ⟨y,go,e⟩ := ih (show seen m (m.act _ t a.1,a.2) = seen m z from Prod.ext eq sb) more
      exact ⟨y,⟨z,run,go⟩,e⟩
    | draw i =>
      obtain ⟨rfl,hit⟩ := one
      let z := (b.1,insert i b.2)
      have run : stepM m _ _ (.draw i) b z := ⟨rfl,so ▸ hit⟩
      obtain ⟨y,go,e⟩ := ih (show seen m (a.1,insert i a.2) = seen m z from
        Prod.ext so (congrArg (insert i) sb)) more
      exact ⟨y,⟨z,run,go⟩,e⟩

private theorem oneEnd (m : Made) {g h : ℕ} (w : Word Fr g h) {x : StM m g}
    {b c : StM m h} (p : Executes (stepM m) w x b) (q : Executes (stepM m) w x c) : b=c := by
  induction w with
  | nil => exact p.symm.trans q
  | cons f tail ih =>
    obtain ⟨u,first,ex⟩ := p; obtain ⟨v,other,ey⟩ := q
    cases f <;> obtain ⟨rfl,_⟩ := first <;> obtain ⟨rfl,_⟩ := other <;> exact ih ex ey

private theorem supportAppend {g h k : ℕ} (w : Word Fr g h) (u : Word Fr h k) (b : ℕ) :
    keptByFragments keptFrag b (w.append u) =
      keptByFragments keptFrag b w ∪ keptByFragments keptFrag b u := by
  induction w with
  | nil => simp [Word.append,keptByFragments]
  | cons f tail ih => simp [Word.append,keptByFragments,ih,Finset.union_assoc]

theorem sameBill {g h k : ℕ} (S : Fin (g+1) → Bool) (w : Word Fr g h) (u : Word Fr h k) :
    resource g ⟨k,((localStep S).append w).append u⟩ =
      resource g ⟨k,(w.append (localStep (carried w S))).append u⟩ := by
  simp [resource,supportAppend,localStep,Word.single,keptByFragments,keptFrag]

theorem sameFuture (m : Made) {g h : ℕ} (w : Word Fr g h) (S : Fin (g+1) → Bool)
    {x y : StM m g} {a b : StM m h} (v : valid m x)
    (early : Executes (stepM m) (localStep S) x y)
    (base : Executes (stepM m) w x a) (acted : Executes (stepM m) w y b)
    (eps : NNReal) (C : ℕ → NNReal) {k : ℕ} (u : Word Fr h k) :
    CtM m eps C g x ⟨k,((localStep S).append w).append u⟩ ↔
    CtM m eps C g x ⟨k,(w.append (localStep (carried w S))).append u⟩ := by
  obtain ⟨z,late,e⟩ := runLate m w S early base acted v
  have ab := (executes_append (stepM m) _ _ _ _).mpr ⟨y,early,acted⟩
  have az := (executes_append (stepM m) _ _ _ _).mpr ⟨a,base,late⟩
  change ((_ ∧ calibration eps g _ ≤ C g) ↔ (_ ∧ calibration eps g _ ≤ C g))
  rw [sameBill]
  apply and_congr _ Iff.rfl
  constructor
  · rintro ⟨last,go⟩
    obtain ⟨q,hq,tail⟩ := (executes_append _ _ _ _ _).mp go
    have eq := oneEnd m _ hq ab
    subst q
    obtain ⟨q,exec,_⟩ := replay m u e.symm tail
    exact ⟨q,(executes_append _ _ _ _ _).mpr ⟨z,az,exec⟩⟩
  · rintro ⟨last,go⟩
    obtain ⟨q,hq,tail⟩ := (executes_append _ _ _ _ _).mp go
    have eq := oneEnd m _ hq az
    subst q
    obtain ⟨q,exec,_⟩ := replay m u e tail
    exact ⟨q,(executes_append _ _ _ _ _).mpr ⟨b,ab,exec⟩⟩

end Astra.DeliveredKnock
