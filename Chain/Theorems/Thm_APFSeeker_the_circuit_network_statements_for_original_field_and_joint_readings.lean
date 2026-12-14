/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_the_circuit_network_statements_for_original_field_and_joint_readings
title: Circuit network in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, CircuitNetwork141.lean and its original source and build records.
statement: Exact connectivity on the actual perimeters together with the given interactions.
-/
import Definitions.Def_APFSeeker_TheCircuitNetworkForOriginalFieldAndJointReadings

set_option autoImplicit false

namespace Seeker.CircuitNetwork141

open APFOne.TubesInSpace (corner3 K3 up)

open Seeker.Incidence139 (Place meetingForcesSame)

open Relation (ReflTransGen)

theorem atFace {f : Flux} (h : K3 f) (p : Place) :
    incident f p (faceOf h p) :=
  (h p).exists.choose_spec

theorem sameSquareIff {f : Flux} (h : K3 f) (p q : Place) :
    sameSquare f p q ↔ faceOf h p = faceOf h q := by
  constructor
  · rintro ⟨a, hp, hq⟩
    exact (meetingForcesSame h p _ a (atFace h p) hp).trans
      (meetingForcesSame h q a _ hq (atFace h q))
  · intro eq
    exact ⟨faceOf h p, atFace h p, eq ▸ atFace h q⟩

theorem confinedIff {f : Flux} (h : K3 f) (p q : Place) :
    ReflTransGen (sameSquare f) p q ↔ faceOf h p = faceOf h q := by
  constructor
  · intro walk
    induction walk with
    | refl => rfl
    | tail _ step ih => exact ih.trans ((sameSquareIff h _ _).mp step)
  · intro eq
    exact ReflTransGen.single ((sameSquareIff h _ _).mpr eq)

theorem normalExit {f : Flux} (h : K3 f) (p : Place) :
    ¬ ReflTransGen (sameSquare f) p (up (faceOf h p).1 p) := by
  intro walk
  have he := (confinedIff h _ _).mp walk
  have hc := (atFace h (up (faceOf h p).1 p)).2
  rw [← he] at hc
  have hp := (atFace h p).2
  generalize faceOf h p = a at hp hc
  rcases a with ⟨n,c⟩
  fin_cases n <;> simp [corner3, up] at hp hc <;> omega

/-- An arbitrary succession of square moves cannot even realize a displacement of
    two units along any one of the original grid's three axes. -/
theorem twoStepsOut {f : Flux} (h : K3 f) (p : Place) (j : Fin 3) :
    ¬ ReflTransGen (sameSquare f) p (up j (up j p)) := by
  intro walk
  have he := (confinedIff h _ _).mp walk
  have hc := (atFace h (up j (up j p))).2
  rw [← he] at hc
  have hp := (atFace h p).2
  generalize faceOf h p = a at hp hc
  rcases a with ⟨n,c⟩
  fin_cases n <;> fin_cases j <;> simp [corner3, up] at hp hc <;> omega

/-- Exact gluing criterion with arbitrary added directed interactions. A walk on
    circuit labels lifts using only those interactions and moves inside each square. -/
theorem gluedIff {f : Flux} (h : K3 f) (edge : Place → Place → Prop) (p q : Place) :
    ReflTransGen (fun x y => sameSquare f x y ∨ edge x y) p q ↔
    ReflTransGen (betweenFaces h edge) (faceOf h p) (faceOf h q) := by
  constructor
  · intro walk
    induction walk with
    | refl => exact .refl
    | tail _ step ih =>
      rcases step with internal | crossing
      · rw [← (sameSquareIff h _ _).mp internal]
        exact ih
      · exact ih.tail ⟨_, _, rfl, rfl, crossing⟩
  · have liftWalk {a b : Face} (walk : ReflTransGen (betweenFaces h edge) a b) :
        ∀ u v, faceOf h u = a → faceOf h v = b →
          ReflTransGen (fun x y => sameSquare f x y ∨ edge x y) u v := by
      induction walk with
      | refl =>
        intro u v hu hv
        exact .single (Or.inl ((sameSquareIff h _ _).mpr (hu.trans hv.symm)))
      | tail _ step ih =>
        intro u v hu hv
        obtain ⟨s,t,hs,ht,crossing⟩ := step
        exact ((ih u s hu hs).tail (Or.inr crossing)).tail
          (Or.inl ((sameSquareIff h _ _).mpr (ht.trans hv.symm)))
    intro walk
    exact liftWalk walk p q rfl rfl

private theorem spliceCorners {p q c : Place} {n : Fin 3} (hp : corner3 p n c)
    (hq : corner3 q n c) :
    corner3 (q.1,p.2.1,p.2.2) n c ∧ corner3 (q.1,q.2.1,p.2.2) n c := by
  fin_cases n
  · exact ⟨⟨hq.1,hp.2.1,hp.2.2⟩, ⟨hq.1,hq.2.1,hp.2.2⟩⟩
  · exact ⟨⟨hp.1,hq.2.1,hp.2.2⟩, ⟨hq.1,hq.2.1,hp.2.2⟩⟩
  · exact ⟨⟨hp.1,hq.2.1,hp.2.2⟩, ⟨hp.1,hq.2.1,hq.2.2⟩⟩

/-- Perimeter traversal suffices inside each square. The proof changes one coordinate
    at a time, dropping the identity legs; a diagonal is never used as an edge. -/
theorem alongPerimeter {f : Flux} {p q : Place} (hs : sameSquare f p q) :
    ReflTransGen (perimeter f) p q := by
  obtain ⟨a,hp,hq⟩ := hs
  have leg {u v : Place} (hu : corner3 u a.1 a.2) (hv : corner3 v a.1 a.2)
      (axis : u.2 = v.2 ∨ (u.1 = v.1 ∧ u.2.2 = v.2.2) ∨ (u.1 = v.1 ∧ u.2.1 = v.2.1)) :
      ReflTransGen (perimeter f) u v := by
    by_cases e : u = v
    · exact e ▸ .refl
    · exact .single ⟨⟨a,⟨hp.1,hu⟩,⟨hp.1,hv⟩⟩,e,axis⟩
  obtain ⟨hx,hy⟩ := spliceCorners hp.2 hq.2
  exact ((leg hp.2 hx (Or.inl rfl)).trans (leg hx hy (Or.inr (Or.inl ⟨rfl,rfl⟩)))).trans
    (leg hy hq.2 (Or.inr (Or.inr ⟨rfl,rfl⟩)))

/-- Exact connectivity on the actual perimeters together with the given interactions. -/
theorem gluedPerimeterIff {f : Flux} (h : K3 f) (edge : Place → Place → Prop) (p q : Place) :
    ReflTransGen (fun x y => perimeter f x y ∨ edge x y) p q ↔
    ReflTransGen (betweenFaces h edge) (faceOf h p) (faceOf h q) := by
  rw [← gluedIff]
  constructor
  · exact ReflTransGen.mono (fun _ _ e => e.imp And.left id) _ _
  · intro walk
    induction walk with
    | refl => exact .refl
    | tail _ last ih =>
      rcases last with internal | added
      · exact ih.trans (ReflTransGen.mono (fun _ _ e => Or.inl e) _ _ (alongPerimeter internal))
      · exact ih.tail (Or.inr added)

end Seeker.CircuitNetwork141
