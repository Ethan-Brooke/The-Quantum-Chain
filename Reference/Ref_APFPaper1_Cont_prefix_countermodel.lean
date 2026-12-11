/-
REFERENCE ONLY. Not a Foundation Ledger node (standing rule 11: countermodels stay in reference missions).
DRAFT, not gated, not released.
name: APFPaper1.Continuation.Reference.prefix_restriction_not_automatic
purpose: shows that the bill-comparison hypothesis of C3 (Thm_APFPaper1_Cont_prefix_restriction) cannot be dropped.
model: one context; one fragment; every step allowed; the resource of a word is its length; the calibration
  charges 2 for a word of length one and 0 otherwise; capacity 1. The two-fragment word executes and has bill
  0, so it is in Cont. Its one-fragment initial segment has bill 2 > 1, so it is not. The same model shows the
  whole-word class and the hereditary class differ, and that Cont is inhabited.
what it does not show: nothing about physical resources. The calibration here is not monotone in any physical
  sense; the model only separates the two definitions.
-/
import Definitions.Def_APFPaper1_ContinuationWords

set_option autoImplicit false
namespace APFPaper1.Continuation.Reference
open APFPaper1.Continuation

/-- Number of fragments in a word. -/
def length {Context : Type} {Frag : Context → Context → Type} :
    {g h : Context} → Word Frag g h → Nat
  | _, _, Word.nil _ => 0
  | _, _, Word.cons _ w => length w + 1

abbrev F : Unit → Unit → Type := fun _ _ => Unit

def step : (g h : Unit) → F g h → Unit → Unit → Prop := fun _ _ _ _ _ => True
def resource : (g : Unit) → WordFrom F g → Nat := fun _ w => length w.2
noncomputable def calibration : Unit → Nat → NNReal := fun _ n => if n = 1 then 2 else 0
noncomputable def capacity : Unit → NNReal := fun _ => 1

def one : WordFrom F () := ⟨(), Word.single (g := ()) (h := ()) ()⟩
def two : WordFrom F () :=
  ⟨(), Word.cons (g := ()) (h := ()) (k := ()) () (Word.single (g := ()) (h := ()) ())⟩

theorem one_isPrefix_two : IsPrefix one two :=
  ⟨Word.single (g := ()) (h := ()) (), rfl⟩

theorem two_executes : Executes step two.2 () () := by
  show ∃ y : Unit, step () () () () y ∧ ∃ y' : Unit, step () () () y y' ∧ y' = ()
  exact ⟨(), trivial, (), trivial, rfl⟩

theorem prefix_restriction_not_automatic :
    IsPrefix one two ∧
      Cont step resource calibration capacity () () two ∧
      ¬ Cont step resource calibration capacity () () one := by
  refine ⟨one_isPrefix_two, ⟨⟨(), two_executes⟩, ?_⟩, ?_⟩
  · show calibration () (resource () two) ≤ capacity ()
    simp [calibration, resource, two, length, capacity, Word.single]
  · intro h
    have h2 : (2 : NNReal) ≤ 1 := by
      simpa [calibration, resource, one, length, capacity, Word.single] using h.2
    exact absurd h2 (not_le.mpr one_lt_two)

end APFPaper1.Continuation.Reference
