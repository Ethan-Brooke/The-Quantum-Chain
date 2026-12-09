import InstalledBoundary

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6 APFPaper6.TwoWaysGrid
open APFOne.RemoteRepair APFOne.TurnWriter APFOne.WriterIdentity
open APFOne.FormationSelection APFOne.RecordedArrival

namespace APFOne.AxisSupport

def coord : Fin 3 → V3 → Int
  | ⟨0,_⟩, p => p.x
  | ⟨1,_⟩, p => p.y
  | ⟨2,_⟩, p => p.z

def supported (i : Fin 3) (F : JField) (k : Int) : Prop :=
  ∀ p q, coord i p % 2 ≠ k % 2 → F p q = zeroJ

def followsOneAxisClass (i : Fin 3) {g : Ctx} (x : St g) : Prop :=
  ∃ k, supported i x.1.2 k

private def tickValue (i a : Fin 3) (k : Int) := if i = a then k+1 else k

private theorem neighbors (i a : Fin 3) (p : V3) (k : Int)
    (off : coord i p % 2 ≠ tickValue i a k % 2) :
    coord i (MarkGrid.behind a p) % 2 ≠ k % 2 ∧
    coord i (MarkGrid.ahead a p) % 2 ≠ k % 2 := by
  fin_cases i <;> fin_cases a <;> simp [coord, tickValue, MarkGrid.behind, MarkGrid.ahead] at * <;> omega

private theorem tick_first (i a : Fin 3) (F : JField) (k : Int) (on : supported i F k) :
    supported i (tickFirst a F) (tickValue i a k) := by
  intro p q off
  obtain ⟨hb,hf⟩ := neighbors i a p k off
  simp [tickFirst,MarkGrid.tickField,on _ q hb,on _ q hf,swapJ,MarkWorld.relay,zeroJ]

private theorem tick_second (i a : Fin 3) (F : JField) (k : Int) (on : supported i F k) :
    supported i (tickSecond a F) k := by
  intro p q off
  simp [tickSecond,MarkGrid.tickField,fun r => on p r off,MarkWorld.relay,zeroJ]

private theorem gain (i : Fin 3) (b : Bool) (p : V3) (s : Bool) (F : JField) (k : Int)
    (on : supported i F k) : supported i (madeF b p s F) k := by
  intro v w off
  cases b with
  | true =>
    by_cases hv : v = p
    · subst v
      cases s <;> simp [madeF,madeFirstF,on p w off,TwoWays.gainFirst,zeroJ]
    · simp [madeF,madeFirstF,hv]
  | false =>
    by_cases hw : w = p
    · subst w
      cases s <;> simp [madeF,madeSecondF,on v p off,TwoWays.gainSecond,MarkWorld.partOn,zeroJ]
    · simp [madeF,madeSecondF,hw]

private theorem pair_gain (i : Fin 3) (a : GCtx) (b : MCtx) (p : V3) (u : Bool) (x : St (a,b)) :
    followsOneAxisClass i (act (Fr.grid b (.mkPair a p u)) x) := by
  refine ⟨coord i p, fun v w off => ?_⟩
  have h : v ≠ p := fun e => off (congrArg (fun s => coord i s % 2) e)
  change onlyAtJ p p _ v w = zeroJ
  simp [onlyAtJ,h]

private theorem preserved (i : Fin 3) {g h : Ctx} (f : Fr g h) (x : St g)
    (has : followsOneAxisClass i x) : followsOneAxisClass i (act f x) := by
  obtain ⟨k,on⟩ := has
  cases f with
  | marks => exact ⟨k,on⟩
  | knockBoth =>
    refine ⟨k,fun p q off => ?_⟩
    change turnJ (x.1.2 p q) = zeroJ
    exact (turnJ_eq_zeroJ_iff _).mpr (on p q off)
  | grid b f =>
    cases f with
    | rd | rdPair => exact ⟨k,on⟩
    | mk way p side => exact ⟨k,gain i way p side x.1.2 k on⟩
    | mkPair p side => exact pair_gain _ _ _ _ _ _
    | tick1 => exact ⟨_,tick_first i _ _ k on⟩
    | tick2 => exact ⟨k,tick_second i _ _ k on⟩

private theorem word_preserves (i : Fin 3) {g h : Ctx} (w : Word Fr g h) (x : St g) (y : St h)
    (has : followsOneAxisClass i x) (run : Executes step w x y) : followsOneAxisClass i y := by
  induction w with
  | nil => exact run ▸ has
  | cons f w ih =>
    obtain ⟨z,⟨_,rfl⟩,tail⟩ := run
    exact ih _ _ (preserved i f x has) tail

private theorem at_writer (i : Fin 3) {g h : Ctx} (f : Fr g h) (x : St g) (r : GridRec)
    (hit : fragmentWriter f = some r) : followsOneAxisClass i (act f x) := by
  cases f with
  | grid b z =>
    cases z <;> simp [fragmentWriter,gridWriter] at hit
    exact pair_gain _ _ _ _ _ _
  | marks | knockBoth => contradiction

/-- All surviving first-way sites share one parity in each of the three coordinates. -/
theorem after_writer (i : Fin 3) {g h : Ctx} (w : Word Fr g h) (x : St g) (y : St h)
    (r : GridRec) (appears : containsWriter r w) (run : Executes step w x y) :
    followsOneAxisClass i y := by
  induction w with
  | nil => exact False.elim appears
  | cons f w ih =>
    obtain ⟨z,⟨_,rfl⟩,tail⟩ := run
    rcases appears with hit | later
    · exact word_preserves i w _ _ (at_writer i f x r hit) tail
    · exact ih _ _ later tail

private theorem probe_value (C : NNReal) (hC : 1 ≤ C) (i : Fin 3) (k : Int) (s : V3)
    (y : St gTwo) (on : supported i y.1.2 k) (can : InClass C gTwo y (probe s)) :
    coord i s % 2 = k % 2 := by
  by_contra off
  have h := (probe_iff C hC s y).mp can
  simp [openPairAt,pairOpen, on s s off,gainPair,zeroJ] at h

/-- Exact class-level consequence of formation. The initial missing record may
belong to a preparation in any original context, and the prefix has no bill restriction. -/
theorem reached_probes_agree_in_every_coordinate (C : NNReal) (hC : 1 ≤ C) (p : V3)
    {g : Ctx} (w : Word Fr g gTwo) (z : St g) (y t : St gTwo)
    (absent : z.1.1 (pairKey p) = false) (run : Executes step w z y)
    (same : InClass C gTwo y = InClass C gTwo t)
    (service : InClass C gTwo t (pKeepTwo p).val)
    (a b : V3) (ha : InClass C gTwo t (probe a)) (hb : InClass C gTwo t (probe b))
    (i : Fin 3) : coord i a % 2 = coord i b % 2 := by
  rw [← same] at service ha hb
  obtain ⟨⟨_,serves⟩,_⟩ := service
  have now := ((ServingMotion.executes_iff p y _).mp serves).1
  have ever := (endpoint_flag_iff w z y (0,0) p false run).mp now
  change z.1.1 (pairKey p) = true ∨ _ at ever
  rw [absent] at ever
  obtain ⟨k,on⟩ := after_writer i w z y (pairKey p) (ever.resolve_left (by decide)) run
  exact (probe_value C hC i k a y on ha).trans (probe_value C hC i k b y on hb).symm

private theorem two_site_probes (C : NNReal) (hC : 1 ≤ C) (p q s : V3) :
    InClass C gTwo (target p q) (probe s) ↔ s = p ∨ s = q := by
  rw [probe_iff C hC]
  change pairOpen false (field p q s s) ↔ _
  by_cases hp : s = p
  · subst s
    simp [field,ByTheTie.at_the_tie_only_the_side_opposed_can_be_gained_and_each_way_can_gain_either_side.2.1]
  · by_cases hq : s = q
    · subst s
      simp [field,onlyAtJ,hp,ByTheTie.at_the_tie_only_the_side_opposed_can_be_gained_and_each_way_can_gain_either_side.2.1]
    · simp [field,onlyAtJ,hp,hq,pairOpen,gainPair,zeroJ]

theorem scalar_parity_test_at_two_sites (C : NNReal) (hC : 1 ≤ C) (p q : V3) :
    compatibleProbeParities C (target p q) ↔ parity p = parity q := by
  constructor
  · intro h
    exact h p q ((two_site_probes C hC p q p).mpr (Or.inl rfl))
      ((two_site_probes C hC p q q).mpr (Or.inr rfl))
  · intro equal a b ha hb
    rcases (two_site_probes C hC p q a).mp ha with rfl | rfl <;>
      rcases (two_site_probes C hC _ _ b).mp hb with rfl | rfl <;> simp_all

theorem scalar_parity_passes_but_occupant_is_unreachable (C : NNReal) (hC : 1 ≤ C) :
    let p : V3 := ⟨0,0,0⟩
    let q : V3 := ⟨1,1,0⟩
    let t := target p q
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC
    let a := Retarget.alignment C hr p (field p q)
    Retarget.Proposed C hr {⟨gTwo,a⟩} ∧
    APFB01.physicalClass (InClass C gTwo) t = a.carrier ∧
    pKeepTwo p ∈ Retarget.joints C hr gTwo a.carried ∧
    InClass C gTwo t (pKeepTwo p).val ∧
    Executes step (pKeepTwo p).val.2 t (ServingMotion.finish t) ∧
    calibration gTwo (resource gTwo (pKeepTwo p).val) = 3 ∧
    compatibleProbeParities C t ∧
    (∀ {g : Ctx} (w : Word Fr g gTwo) (z : St g) (y : St gTwo),
      z.1.1 (pairKey p) = false → Executes step w z y →
      APFB01.physicalClass (InClass C gTwo) y ≠ a.carrier) := by
  intro p q t hr a
  obtain ⟨typed,joint,served,run,price⟩ := Retarget.field_transfer_from_pass223 C hC p (field p q)
  refine ⟨typed,rfl,joint,served,run,price,(scalar_parity_test_at_two_sites C hC p q).2 (by decide),?_⟩
  intro g w z y missing ran sameClass
  have hp := (two_site_probes C hC p q p).2 (Or.inl rfl)
  have hq := (two_site_probes C hC p q q).2 (Or.inr rfl)
  have axis := reached_probes_agree_in_every_coordinate C hC p w z y t missing ran
    (congrArg (Quot.lift (InClass C gTwo) (fun _ _ e => e)) sameClass) served p q hp hq 0
  exact (by decide : coord 0 p % 2 ≠ coord 0 q % 2) axis

#print axioms after_writer
#print axioms reached_probes_agree_in_every_coordinate
#print axioms scalar_parity_test_at_two_sites
#print axioms scalar_parity_passes_but_occupant_is_unreachable
end APFOne.AxisSupport

