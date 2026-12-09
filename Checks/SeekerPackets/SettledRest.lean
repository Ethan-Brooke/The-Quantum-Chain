import SettledPair
set_option autoImplicit false
open Seeker.RingTest Seeker.Core APFOne.FamilyOnTheRing APFSib.UnitWays
open APFPaper5.K1.SideAndRing APFClosedWorld.Occupant
namespace Seeker.Settled

-- Primary algebra using only closing a mark and juxtaposition.
def same (p q : LawsOfForm.Expr) : LawsOfForm.Expr :=
  .beside (.cross (.beside p q)) (.cross (.beside (.cross p) (.cross q)))
def form : LawsOfForm.Expr := same (same (.var 0) (.var 1)) (same (.var 2) (.var 3))
def inputs (x y : D) : Nat → Bool
  | 0 => x.1
  | 1 => x.2
  | 2 => y.1
  | 3 => y.2
  | _ => false

theorem readsForm (x y : D) :
    LawsOfForm.eval (inputs x y) form = true ↔ evenPair x y := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,l⟩ := y
  unfold evenPair
  cases i <;> cases j <;> cases k <;> cases l <;> decide

theorem common (x y : D) (σ : Nat → Bool) (t : Nat) :
    evenPair (Q.run σ x t) (Q.run σ y t) ↔ evenPair x y := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Place.run,Place.run]
    cases σ t
    · exact ih
    · exact (turns _ _).1.trans ih

def reports (x : D) (σ : Nat → Bool) (t : Nat) (r : D) : Prop :=
  (r.1 = true ↔ Q.recordProfile x σ t false) ∧
  (r.2 = true ↔ Q.recordProfile x σ t true)

theorem restReports (x : D) (σ : Nat → Bool) (t : Nat) (h : σ t = false) (r : D) :
    reports x σ t r ↔ r = Q.run σ x t := by
  unfold reports
  rw [atRest,atRest,h]
  simp [Place.outAt, Q,restOrKnockPlace,Prod.ext_iff]

theorem anyRest (x y : D) (σ : Nat → Bool) (t : Nat) (h : σ t = false) :
    ∃ u v, reports x σ t u ∧ reports y σ t v ∧
      (LawsOfForm.eval (inputs u v) form = true ↔ readRun (familyOf x y)) := by
  refine ⟨Q.run σ x t,Q.run σ y t,(restReports x σ t h _).mpr rfl,
    (restReports y σ t h _).mpr rfl,?_⟩
  rw [readsForm,common,exactPhase,familyPhase]

-- Even all record histories at an equally initialized place cannot supply a joint bit
-- under the fixed-kind step hypothesis alone.
theorem sameProfiles {X K : Type} (P : Place X K) (ok : OccupantSteps P)
    (x y : X) (h : P.out x = P.out y) : P.recordProfile x = P.recordProfile y := by
  funext σ t i
  have eq (n : Nat) := (commonWord P ok σ x y n).mpr h
  have f : P.outAt σ x i = P.outAt σ y i := by
    funext n
    unfold Place.outAt
    rw [eq]
  unfold Place.recordProfile Place.RestsAt
  rw [eq,eq,f]

theorem noBlankReader {X K : Type} (P : Place X K) (ok : OccupantSteps P)
    (start : D → D → X) (blank : ∀ x y, P.out (start x y) = P.out (start a a)) :
    ¬ ∃ read : ((Nat → K) → Nat → Bool → Prop) → Prop, ∀ x y,
       read (P.recordProfile (start x y)) ↔ evenPair x y := by
  rintro ⟨read,h⟩
  have no := h a b
  rw [sameProfiles P ok _ _ (blank a b)] at no
  have bad := no.mp ((h a a).mpr (by unfold evenPair; decide))
  exact (by unfold evenPair; decide : ¬ evenPair a b) bad

theorem tableChecks (w v : UWay) :
    overlapU w v = overlapU v w ∧ overlapU (knockU w) (knockU v) = overlapU w v ∧
    overlapU (oppU w) v = -overlapU w v ∧ overlapU w (oppU v) = -overlapU w v ∧
    (w.1 ≠ v.1 → overlapU w v = 0) := by
  obtain ⟨i,j,k⟩ := w
  obtain ⟨l,m,n⟩ := v
  cases i <;> cases j <;> cases k <;> cases l <;> cases m <;> cases n <;> decide

end Seeker.Settled
