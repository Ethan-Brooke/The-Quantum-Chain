import RecordedTaskSelection
import Price

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFB07Target
open APFOne.TurnWriter APFOne.RemoteRepair APFOne.RecordedArrival APFOne.WriterIdentity

namespace APFOne.FormationSelection

/-- A necessary condition expressed solely in the affordable continuations
of the terminal carrier. The probes are observations, separate from the bill. -/
def compatibleProbeParities (C : NNReal) (x : St gTwo) : Prop :=
  ∀ a b, InClass C gTwo x (probe a) → InClass C gTwo x (probe b) → parity a = parity b

theorem formation_restricts_affordable_probes (C : NNReal) (hC : 1 ≤ C) (p : V3)
    (t : St gTwo) (formed : paidArrival C p t) : compatibleProbeParities C t := by
  obtain ⟨w,z,y,absent,run,same,serves,_⟩ := formed
  have now := ((ServingMotion.executes_iff p y _).mp serves).1
  have ever := (endpoint_flag_iff w z y (0,0) p false run).mp now
  change z.1.1 (pairKey p) = true ∨ _ at ever
  rw [absent] at ever
  have localized := after_a_writer_only_one_parity w z y (pairKey p)
    (ever.resolve_left (by decide)) run
  have profiles : InClass C gTwo y = InClass C gTwo t :=
    congrArg (Quot.lift (InClass C gTwo) (fun _ _ h => h)) same
  intro a b ha hb
  by_contra different
  exact mono_excludes_two_probes C hC a b different y localized
    ⟨profiles ▸ ha,profiles ▸ hb⟩

/-- Selection at the full recorded target, the unique original protocol bill,
and failure of the observable necessary condition hold for one B06 carrier. -/
theorem selected_task_and_minimum_do_not_force_formation (C : NNReal) (hC : 1 ≤ C)
    (p q : V3) (different : parity p ≠ parity q) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC
    let a := Retarget.alignment C hr p (field p q)
    let I := taskInterface C p
    Retarget.Proposed C hr {⟨gTwo,a⟩} ∧
    pKeepTwo p ∈ Retarget.joints C hr gTwo a.carried ∧
    InClass C gTwo (target p q) (pKeepTwo p).val ∧
    (∀ u ∈ Retarget.joints C hr gTwo a.carried,
      3 ≤ calibration gTwo (resource gTwo u.val) ∧
      (calibration gTwo (resource gTwo u.val) = 3 ↔ resource gTwo u.val = resource gTwo (pKeepTwo p).val)) ∧
    IsCheapestAmong I (Admissible I) (heldTwo p) ∧ ControlledSelection I (Admissible I) ∧
    (¬ compatibleProbeParities C (target p q)) ∧ ¬ paidArrival C p (target p q) := by
  dsimp only
  obtain ⟨occ,_,_,_,joint,ready,_⟩ := two_site_B06_writer_boundary C hC p q different
  obtain ⟨best,R4⟩ := actual_minimum_and_R4 C hC p
  obtain ⟨atP,atQ⟩ := target_accepts_both C hC p q different
  have excluded : ¬ compatibleProbeParities C (target p q) :=
    fun h => different (h p q atP atQ)
  exact ⟨occ,joint,ready,full_service_minimum_iff_same_records C _ p q,best,R4,excluded,
    fun arrival => excluded (formation_restricts_affordable_probes C hC p _ arrival)⟩

#print axioms formation_restricts_affordable_probes
#print axioms selected_task_and_minimum_do_not_force_formation
end APFOne.FormationSelection
