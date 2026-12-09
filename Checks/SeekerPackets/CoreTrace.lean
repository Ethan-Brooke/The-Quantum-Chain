import RingBoundary
import Definitions.Def_APFPaper5_K2_UnderCall33AKeptRecordOverAStretchIsAMarkThatStaysDrawnThroughTheStretch
import Theorems.Thm_APFPaper5_K1_Spencer_Browns_modulator_steps_its_two_outputs_by_the_quarter_turn_his_crossing_fed_back_is_one_distinction_turned_over_and_his_memory_settles

/- One knock includes its starting state and all four synchronous eightStep ticks.
   A whole wave has two knocks. No feedback, external reference or address is inserted. -/
set_option autoImplicit false
namespace Seeker.Core
open Seeker.RingTest LawsOfForm APFPaper5.K1 APFPaper5.K1.SideAndRing
open APFPaper5.K2.KeptRecordOnAStretch

theorem normal (z : St) (h : held z) : state (readD z) = z := by
  obtain ⟨i,s⟩ := z
  cases i
  · rcases settled_at_unmarked_input_is_one_of_two s h with rfl | rfl <;> rfl
  · rcases settled_at_marked_input_is_one_of_two s h with rfl | rfl <;> rfl

def trace (z : St) (i : Fin 8) (t : Nat) : Bool := settle eightStep (!z.1) t z.2 i
def kept (z : St) (i : Fin 8) := KeepsRecordOn (trace z i) 0 5
def survivor : D → Fin 8
  | (false,false) => 6
  | (true,false)  => 3
  | (true,true)   => 7
  | (false,true)  => 2

theorem fiveSamples (z : St) (i : Fin 8) :
    kept z i ↔ trace z i 0 = true ∧ trace z i 1 = true ∧ trace z i 2 = true ∧
      trace z i 3 = true ∧ trace z i 4 = true := by
  constructor
  · intro h
    exact ⟨h 0 (by decide) (by decide), h 1 (by decide) (by decide),
      h 2 (by decide) (by decide), h 3 (by decide) (by decide), h 4 (by decide) (by decide)⟩
  · rintro ⟨h0,h1,h2,h3,h4⟩ t _ ht
    have h : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem completeTrace (z : St) (h : held z) (i : Fin 8) :
    kept z i ↔ i = survivor (readD z) := by
  rw [fiveSamples, ← normal z h]
  generalize readD z = x
  obtain ⟨r,s⟩ := x
  cases r <;> cases s <;> fin_cases i <;> decide

theorem waveClears (z : St) (h : held z) (i : Fin 8) :
    ¬ (kept z i ∧ kept (knock z) i) := by
  rw [← normal z h]
  generalize readD z = x
  rw [(stateFacts x).2.2,completeTrace _ (stateFacts x).1,
    completeTrace _ (stateFacts (J x)).1,(stateFacts x).2.1,(stateFacts (J x)).2.1]
  rintro ⟨rfl,e⟩
  obtain ⟨r,s⟩ := x
  cases r <;> cases s <;> revert e <;> decide

-- The second knock of a fixed two-knock run reads the original mark 5 on output 3.
theorem slotFiveOnThree (z : St) (h : held z) :
    kept (knock z) 3 ↔ z.2 5 = true := by
  change kept (knock z) 3 ↔ z.2 (slot a) = true
  rw [existingMarks _ h, ← normal z h]
  generalize readD z = x
  rw [(stateFacts x).2.2, completeTrace _ (stateFacts (J x)).1,
      (stateFacts _).2.1, (stateFacts _).2.1]
  obtain ⟨r,s⟩ := x
  cases r <;> cases s <;> decide

theorem nativeGuard (c : APFOne.FamilyOnTheRing.Ctx2) (hc : held c.1) :
    0 < against [c] ↔ kept (knock c.1) 3 := by
  rw [slotFiveOnThree _ hc]
  exact existingGuard a c hc

end Seeker.Core
