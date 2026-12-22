/-
name: APFVoid_three_neighbour_exchanges_the_relay_and_the_same_three_back_make_the_mounted_inlet_whatever_stands_between
title: Three neighbour exchanges, the relay, and the same three back make the mounted inlet, whatever stands between
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. All four entries use the same ordinary cross of the world of marks.
 2. Three exchanges of neighbours bring the far port beside the near one; the relay acts; the exchanges back restore the rest.
    This holds with anything in the cells between, and the home reference is untouched.
 3. With only the far port filled the relay is told from a map that ignores it.
note: The inlet is mounted from outside: its spatial connections are assumed, and an old native word cannot supply them (FiveTrials093). A conditional apparatus, not a new input. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheCellsBetweenTheTwoPortsTheirExchangesAndTheRelayBesideTheNearPort
import Theorems.Thm_APFVoid_a_two_port_relay_mounted_at_the_inlet_gives_plus_four_nought_or_minus_four_and_leaves_every_other_cell_as_it_was
import Definitions.Def_APFVoid_TheTwoPortRelayMountedAtTheInletOfWriter093ItsSettingsAndTheFieldEachGives

set_option autoImplicit false

namespace Astra.InletWiring093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField zeroJ)

open APFOne.TicksBeforePair (site)

open Seeker.Ports093 (port93)

open Astra.InletRelay093 (Setting lane output route)

/-- All four scalar components of the joint use this same ordinary mark-world
    cross. Its own record book is arbitrary. The spatial wiring has a separate tariff. -/
theorem crossLane (g : Fin 3) (book : MarkWorld.Rc → Bool) (a b : ℤ × ℤ) :
    Executes MarkWorld.step (Word.single (.cross g)) (book,⟨a.1,a.2,b.1,b.2⟩) (book,lane a b) ∧
    MarkWorld.kf (.cross g) = ∅ := ⟨⟨_,⟨trivial,rfl⟩,rfl⟩,rfl⟩

/-- A reverse-input test discriminates this relay from a map that ignores port two. -/
theorem reverseInput (j : TwoWays.Joint2) :
    output .like zeroJ j = (turnJ j,turnJ (turnJ (turnJ j))) ∧
    output .opposed zeroJ j = (turnJ j,turnJ j) := by
  cases j with
  | mk a b =>
    simp [output,InletRelay093.mix,lane,MarkWorld.relay,turnJ,turn_eq,zeroJ]

theorem adjacent :
    MarkGrid.ahead 2 left = near ∧ MarkGrid.ahead 2 near = middle ∧
    MarkGrid.ahead 2 middle = far ∧ MarkGrid.ahead 2 far = right ∧
    (∀ z, strip z ≠ site) := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro z eq
  have h := congrArg V3.y eq
  change (-2:ℤ)=0 at h; omega

theorem swaps (F : JField) :
    pull gather F = swap near middle (swap middle far (swap far right F)) ∧
    pull gather.symm F = swap far right (swap middle far (swap near middle F)) := by
  constructor <;> funext p q <;> by_cases h : p=site <;> simp [swap,pull,gather,h]

private theorem leftFixed : gather left = left := by decide +kernel

private theorem meetsRight : gather near = right := by decide +kernel

/-- No blank ancilla condition. The three intermediate cells may carry arbitrary
    joints; ungathering restores each of them, on the same raw field. -/
theorem exactCircuit (s : Setting) (F : JField) : circuit s F = route s F := by
  funext p q
  by_cases atHome : p=site
  · subst p
    have l : gather.symm q = left ↔ q=left := by rw [Equiv.symm_apply_eq,leftFixed]
    have r : gather.symm q = near ↔ q=right := by rw [Equiv.symm_apply_eq,meetsRight]
    simp [circuit,pull,meet,route,l,r,leftFixed,meetsRight]
  · simp [circuit,pull,meet,route,atHome]

theorem homeAtEverySwap (z : ℤ) (F : JField) :
    swap (strip z) (strip (z+1)) F site site = F site site := by
  have h := adjacent.2.2.2.2
  simp [swap,pull,Equiv.swap_apply_def,Ne.symm (h z),Ne.symm (h (z+1))]

end Astra.InletWiring093
