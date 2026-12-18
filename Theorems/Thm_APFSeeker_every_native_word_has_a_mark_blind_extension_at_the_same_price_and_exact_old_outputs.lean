/-
APF Foundation Ledger — private research, Seeker 256
name: APFSeeker_every_native_word_has_a_mark_blind_extension_at_the_same_price_and_exact_old_outputs
title: Removing mark reads preserves successful whole outputs and removes dependence of the grid path on the marks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Timing247, Contact249 and Arrival255.
statement: Removing mark reads preserves successful whole outputs and removes dependence of the grid path on the marks. Original supplied world. Comparison before service, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_clock_step_is_unconditional_and_a_mark_dependent_guard_leaves_the_whole_room_unchanged

set_option autoImplicit false

namespace Seeker.Start256

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Read246
open Seeker.Timing247 (onset captured observe tag enter)
open Seeker.Contact249
open Seeker.Origin248 (entrance earlierSign)
open Seeker.Ancestry250 (cutAt high)
open Seeker.Arrival255

theorem eraseReads {g h : Ctx} (w : Word Fr g h) : extendable w := by
  induction w with
  | nil g =>
    refine ⟨.nil _,fun _ => rfl,fun _ _ t => t,?_⟩
    intro x x' y b t
    change x = y at t
    subst y
    exact ⟨x',rfl,b⟩
  | cons f w ih =>
    cases f with
    | grid b f =>
      refine blindStep _ ?_ ih
      intro x x' d r
      change TiedGrid.runs f x.1 at r
      change TiedGrid.runs f x'.1 ∧ TiedGrid.act f x.1 = TiedGrid.act f x'.1
      rw [← d]
      exact ⟨r,rfl⟩
    | knockBoth a =>
      refine blindStep _ ?_ ih
      intro x x' d _
      exact ⟨trivial,congrArg (fun z : TiedGrid.St => (z.1,turnField z.2)) d⟩
    | marks a f =>
      cases f with
      | wire u =>
        refine blindStep _ ?_ ih
        exact fun _ _ d _ => ⟨trivial,d⟩
      | read i =>
        obtain ⟨v,c,p,q⟩ := ih
        refine ⟨v,?_,?_,q⟩
        · intro j
          rw [keptByFragments,c]
          exact (Finset.empty_union _).symm
        · rintro x y ⟨_,⟨_,rfl⟩,e⟩
          exact p x y e

theorem freePath (C : NNReal) {g h : Ctx} (w : Word Fr g h) :
    ∃ v : Word Fr g h, resource g ⟨h,v⟩ = resource g ⟨h,w⟩ ∧
    (∀ x y, Executes step w x y → Executes step v x y) ∧
    ∀ x x' : St g, x.1 = x'.1 → InClass C g x ⟨h,w⟩ → InClass C g x' ⟨h,v⟩ := by
  obtain ⟨v,c,p,q⟩ := eraseReads w
  refine ⟨v,c g,p,?_⟩
  rintro x x' d ⟨⟨y,e⟩,k⟩
  obtain ⟨y',a,_⟩ := q _ _ y d (p _ _ e)
  have hcost : resource g ⟨h,v⟩ = resource g ⟨h,w⟩ := c g
  exact ⟨⟨y',a⟩,by rw [hcost]; exact k⟩

end Seeker.Start256
