/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_a_fixed_receiver_word_only_uses_added_grid_entries_for_admission
title: Extra grid entries enable reads while a common completed word preserves the same field and mark evolution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on admitted concatenation, Paper 37 Supplement v0.17 on recorded outcomes, the original OneWorld action and TiedGrid positive read.
status: Fixed typed words of the original supplied world. A book comparison holds the entire field and marks equal.
statement: Adding positive entries can enable a previously blocked word. A word already executing still executes with the same resulting field and marks and the same charged resource. An extra spent prefix has its own union budget.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_named_fourth_address_write_and_read_keep_the_whole_original_task

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne

namespace Seeker.Book123

private theorem updateBoth (b₁ b₂ : TiedGrid.Rc → Bool)
    (more : ∀ j, b₁ j = true → b₂ j = true) (k : TiedGrid.Rc) :
    ∀ j, Function.update b₁ k true j = true → Function.update b₂ k true j = true := by
  intro j
  by_cases e : j = k
  · simp [e]
  · simpa only [Function.update_of_ne e] using more j

private theorem fragment {g h : Ctx} (f : Fr g h) {x y : St g}
    (field : x.1.2 = y.1.2) (marks : x.2 = y.2)
    (more : ∀ j, x.1.1 j = true → y.1.1 j = true) (runsX : runs f x) :
    runs f y ∧ (act f x).1.2 = (act f y).1.2 ∧ (act f x).2 = (act f y).2 ∧
      ∀ j, (act f x).1.1 j = true → (act f y).1.1 j = true := by
  rcases x with ⟨⟨bx,fx⟩,mx⟩
  rcases y with ⟨⟨by',fy⟩,my⟩
  change fx = fy at field
  change mx = my at marks
  subst fy
  subst my
  cases f with
  | marks a m => exact ⟨runsX,rfl,rfl,more⟩
  | knockBoth => exact ⟨trivial,rfl,rfl,more⟩
  | grid b f =>
    cases f with
    | rd => exact ⟨more _ runsX,rfl,rfl,more⟩
    | rdPair => exact ⟨more _ runsX,rfl,rfl,more⟩
    | mk => exact ⟨runsX,rfl,rfl,updateBoth _ _ more _⟩
    | mkPair => exact ⟨runsX,rfl,rfl,updateBoth _ _ more _⟩
    | tick1 => exact ⟨trivial,rfl,rfl,more⟩
    | tick2 => exact ⟨trivial,rfl,rfl,more⟩

/-- Compare the identical word from inputs differing only by additional positive grid entries. -/
theorem replay {g h : Ctx} (w : Word Fr g h) {x y : St g} {z : St h}
    (field : x.1.2 = y.1.2) (marks : x.2 = y.2)
    (more : ∀ j, x.1.1 j = true → y.1.1 j = true) (run : Executes step w x z) :
    ∃ v, Executes step w y v ∧ z.1.2 = v.1.2 ∧ z.2 = v.2 ∧
      ∀ j, z.1.1 j = true → v.1.1 j = true := by
  induction w with
  | nil =>
    subst z
    exact ⟨y,rfl,field,marks,more⟩
  | cons f rest ih =>
    obtain ⟨_,⟨runsX,rfl⟩,tail⟩ := run
    obtain ⟨runsY,sameField,sameMarks,keeps⟩ := fragment f field marks more runsX
    obtain ⟨v,later,hf,hm,hb⟩ := ih sameField sameMarks keeps tail
    exact ⟨v,⟨act f y,⟨runsY,rfl⟩,later⟩,hf,hm,hb⟩

/-- For two actual completions with identical initial field and marks, even incomparable books
lead to identical field and marks. Both words replay to the same finish from their common upper book. -/
theorem bothFinish {g h : Ctx} (w : Word Fr g h) {x y : St g} {z v : St h}
    (field : x.1.2 = y.1.2) (marks : x.2 = y.2)
    (first : Executes step w x z) (second : Executes step w y v) :
    z.1.2 = v.1.2 ∧ z.2 = v.2 := by
  let upper : St g := ((fun _ => true,x.1.2),x.2)
  obtain ⟨a,runA,fa,ma,_⟩ := replay w (x := x) (y := upper) rfl rfl (fun _ _ => rfl) first
  obtain ⟨b,runB,fb,mb,_⟩ := replay w (x := y) (y := upper) field.symm marks.symm (fun _ _ => rfl) second
  have eq := (Seeker.Pair083.reached83 w runA).symm.trans (Seeker.Pair083.reached83 w runB)
  subst b
  exact ⟨fa.trans fb.symm,ma.trans mb.symm⟩

/-- The same original whole word has the identical bill on the two inputs. -/
theorem admitted {g : Ctx} (C : NNReal) (w : WordFrom Fr g) {x y : St g}
    (field : x.1.2 = y.1.2) (marks : x.2 = y.2)
    (more : ∀ j, x.1.1 j = true → y.1.1 j = true) (ok : InClass C g x w) :
    InClass C g y w := by
  obtain ⟨⟨z,run⟩,budget⟩ := ok
  obtain ⟨v,go,_⟩ := replay w.2 field marks more run
  exact ⟨⟨v,go⟩,budget⟩

/-- A physical test that succeeds only on a blank slot cannot be a fixed native word on all
otherwise identical inputs at the same capacity. The lit comparison sets precisely this slot. -/
theorem noBlankOnly (C : NNReal) (q : APFPaper6.TurnRule3.V3) (s : Seeker.Dispatch.Room)
    (w : WordFrom Fr gTwo) :
    let lit : Seeker.Dispatch.Room := ((Function.update s.1.1 (Seeker.Record119.entry q) true,s.1.2),s.2)
    ¬ (InClass C gTwo s w ∧ ¬ InClass C gTwo lit w) := by
  intro lit witness
  apply witness.2
  apply admitted C w (x := s) (y := lit) rfl rfl _ witness.1
  intro j on
  change Function.update s.1.1 (Seeker.Record119.entry q) true j = true
  by_cases eq : j = Seeker.Record119.entry q
  · simp [eq]
  · simpa only [Function.update_of_ne eq] using on

end Seeker.Book123
