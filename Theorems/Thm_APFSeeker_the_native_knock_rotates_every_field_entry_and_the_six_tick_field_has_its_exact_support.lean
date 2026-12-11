/-
APF Foundation Ledger — Seeker 099 reconstruction.
name: APFSeeker_the_native_knock_rotates_every_field_entry_and_the_six_tick_field_has_its_exact_support
title: A native turn of all four coordinates on every site of the actual named field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Original Seeker 099, the named trial 091, and Sib 325 item 4.
status: A result on the supplied original two-place world.
statement: The reading is faithful on the full field, one native knock is a common factor i, and the six-tick field occupies exactly 23 sites.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheSupportAndFullReturnOfTheNamedKnock
import Theorems.Thm_APFSeeker_the_known_memory_wire_executes_the_native_turn_exactly_on_its_prescribed_memory

set_option autoImplicit false

open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid APFPaper6.MarkGrid
open APFOne APFOne.OccupiedFlight APFOne.TurnWriter
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room)
open Seeker.Ports093 (arrival93 port93)
open Seeker.Derivation (flatFinish zeroGain)
open Seeker.Lineage091 (atSix91)
open Seeker.Contact (Memory)

namespace Seeker.Whole099

/-- The four Gaussian coordinates determine the entire original joint. -/
theorem faithful99 : Function.Injective four99 := by
  rintro ⟨⟨a,b,c,d⟩,⟨w,x,y,z⟩⟩ ⟨⟨a',b',c',d'⟩,⟨w',x',y',z'⟩⟩ e
  have h := And.intro (congrFun e 0) (And.intro (congrFun e 1) (And.intro (congrFun e 2) (congrFun e 3)))
  simpa [four99,Zsqrtd.ext_iff,Num4.mk.injEq,and_assoc] using h

/-- Agreement on the four entries at every address is agreement of the complete field. -/
theorem wholeFaithful99 : Function.Injective fieldRead99 :=
  fun _ _ e => funext fun p => funext fun q => faithful99 (congrFun (congrFun e p) q)

/-- One quarter turn is multiplication by i on the complete four-entry reading. -/
theorem fourTurn99 (j : Joint2) : four99 (CornerScalar.joint (0,1) j) = (⟨0,1⟩ : GaussianInt) • four99 j := by
  funext k
  fin_cases k <;> apply Zsqrtd.ext <;>
    simp [four99,CornerScalar.joint,CornerScalar.num,cmul,Pi.smul_apply,smul_eq_mul,
      Zsqrtd.re_mul,Zsqrtd.im_mul]

/-- A single original coupled fragment rotates all four entries at every address by that same i. -/
theorem allSites99 (x : Room) (p q : V3) :
    fieldRead99 (act knock x).1.2 p q = (⟨0,1⟩ : GaussianInt) • fieldRead99 x.1.2 p q := by
  change four99 (turnField x.1.2 p q) = _
  rw [fieldTurn99]
  exact fourTurn99 _

/-- The complete return joint before the writer filter is equivariant for the native knock. -/
theorem arrivalTurn99 (F : JField) :
    arrival93 (turnField F) = CornerScalar.joint (0,1) (arrival93 F) := by
  simp only [arrival93,fieldTurn99,fly,(CornerScalar.tick (0,1) _ _).2]
  rfl

end Seeker.Whole099

namespace Seeker.Support099

/-- The field used for the support calculation is the field at the reached original six-tick cut. -/
theorem reachedSix99 (m : Memory) : (atSix91 (flatFinish m)).1.2 = six99 := by
  have loc : (flatFinish m).1.2 = origin99 := (CornerScalar.localized _ _ _ _).symm
  exact congrArg (fun F => fly (fly F)) loc

private theorem neighbors (k : Fin 3) (q : V3) : ahead k (behind k q) = q ∧ behind k (ahead k q) = q := by
  rcases q with ⟨x,y,z⟩
  fin_cases k <;> simp [ahead,behind]

private theorem nextSupport (k : Fin 3) (F : JField) (s : Finset Place99) (h : covers99 F s) :
    covers99 (tickSecond k F) (grow99 k s) := by
  intro p q out
  have hb : F p (behind k q) = zeroJ := by
    apply h
    intro mem
    exact out (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(p,behind k q),mem,Prod.ext rfl (neighbors k q).1⟩))
  have ha : F p (ahead k q) = zeroJ := by
    apply h
    intro mem
    exact out (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(p,ahead k q),mem,Prod.ext rfl (neighbors k q).2⟩))
  simp only [tickSecond,tickField,hb,ha]
  rfl

private theorem flightSupport (F : JField) (s : Finset Place99) (h : covers99 F s) :
    covers99 (fly F) (lap99 s) := nextSupport 0 _ _ (nextSupport 2 _ _ (nextSupport 1 _ _ h))

/-- The finite set contains all and only nonzero addresses on the complete original field. -/
theorem exactSupport99 (m : Memory) (p q : V3) :
    (atSix91 (flatFinish m)).1.2 p q ≠ zeroJ ↔ (p,q) ∈ occupied99 := by
  have singleton : covers99 origin99 {(site,site)} := by
    intro a b out
    have off : ¬(a = site ∧ b = site) := by
      rintro ⟨rfl,rfl⟩
      exact out (Finset.mem_singleton_self _)
    simp [origin99,onlyAtJ,off]
  have span := flightSupport _ _ (flightSupport _ _ singleton)
  rw [reachedSix99]
  simp only [occupied99,Finset.mem_filter]
  exact ⟨fun nz => ⟨Classical.byContradiction fun off => nz (span p q off),nz⟩,And.right⟩

/-- Two complete ports and 21 other occupied sites lie in the 27-site six-tick stencil. -/
theorem counts99 : stencil99.card = 27 ∧ occupied99.card = 23 ∧ ports99 ⊆ occupied99 ∧
    ports99.card = 2 ∧ complement99.card = 21 := by decide +kernel

end Seeker.Support099
