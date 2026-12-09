import PrewriteReference
import OriginalInlet

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
namespace APFOne.RemotePartition

abbrev Amp := GeometricPackets.Amp

/-- Whole two-way grid cells. The same set is used before both original first writes. -/
def apertures : List (V3 × V3) :=
  [(⟨-1,-1,-1⟩,⟨1,1,1⟩),(⟨-1,1,1⟩,⟨1,-1,1⟩),(⟨-1,1,1⟩,⟨1,1,1⟩),
   (⟨1,-1,-1⟩,⟨-1,-1,-1⟩),(⟨1,-1,-1⟩,⟨-1,1,-1⟩),(⟨1,1,1⟩,⟨-1,-1,-1⟩)]

def takeField (F : JField) : JField := fun p q => if (p,q) ∈ apertures then F p q else zeroJ
def keepField (F : JField) : JField := fun p q => if (p,q) ∈ apertures then zeroJ else F p q
def keep (x : St gTwo) : St gTwo := ((x.1.1,keepField x.1.2),x.2)

theorem apertures_checked : apertures.Nodup ∧ apertures.length = 6 ∧ (site,site) ∉ apertures := by
  decide +kernel

theorem partition (F : JField) (p q : V3) :
    TwoWays.jadd (keepField F p q) (takeField F p q) = F p q ∧
    (keepField F p q = zeroJ ∨ takeField F p q = zeroJ) := by
  by_cases h : (p,q) ∈ apertures
  · refine ⟨?_,Or.inl (if_pos h)⟩
    change TwoWays.jadd (if _ then zeroJ else F p q) (if _ then F p q else zeroJ) = _
    rw [if_pos h,if_pos h]
    apply Prod.ext <;> apply Num4.ext <;> simp [TwoWays.jadd,nadd,zeroJ]
  · refine ⟨?_,Or.inr (if_neg h)⟩
    change TwoWays.jadd (if _ then zeroJ else F p q) (if _ then F p q else zeroJ) = _
    rw [if_neg h,if_neg h]
    apply Prod.ext <;> apply Num4.ext <;> simp [TwoWays.jadd,nadd,zeroJ]

theorem entire_local (x : St gTwo) : (keep x).1.2 site site = x.1.2 site site := by
  change (if (site,site) ∈ apertures then zeroJ else x.1.2 site site) = _
  rw [if_neg apertures_checked.2.2]

theorem same_writer (x y : St gTwo) : step gTwo gTwo (writer site) (keep x) y ↔
    step gTwo gTwo (writer site) x y := by
  rw [WriterBoundary.writer_rule,WriterBoundary.writer_rule,entire_local]
  rfl

/-- After separating the remote cells the identical named writer and keeper reach
    their literal old cut and finish, with the original marks and bill. The
    equations concern the two fields of a partition; they do not execute a splitter. -/
theorem retained_service (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (r a : Bool) :
    let x := WriterBoundary.arrival r a
    let z := RouteService.cut r a
    let endState := GridFollower.terminal r a
    let server := FirstPairRecord.fullProtocol site
    step gTwo gTwo (writer site) (keep x) z ∧
    Executes step server.val.2 (keep x) endState ∧ InClass C gTwo (keep x) server.val ∧
    server ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    (∀ t ∈ (alignTwo C hr site).carried,t.val (APFB01.physicalClass (InClass C gTwo) endState) = true) ∧
    (∀ D : Dist gTwo,supportOf gTwo server D = supportOf gTwo (pKeepTwo site) D) ∧
    resource gTwo server.val = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (resource gTwo server.val) = 3 ∧
    (∀ n, OriginalInlet.chart n ((keep x).1.2 site site) = SourceComparison.required r n) := by
  dsimp only
  have service := WriterBoundary.discarded_reference_service C hc hr r a (fun _ _ => zeroJ) rfl
  obtain ⟨word,_,_,_,member,task,support,bill,price⟩ := service
  have orig := PortService.full_service C hc hr a r
  obtain ⟨_,_,write,_,_,go,adm,_,_,_,_,_,_⟩ := orig
  have wr := (same_writer _ _).mpr write
  rw [word] at go
  obtain ⟨mid,old,tail⟩ := go
  have eq : mid = RouteService.cut r a := old.2.trans write.2.symm
  subst mid
  have run : Executes step (FirstPairRecord.fullProtocol site).val.2
      (keep (WriterBoundary.arrival r a)) (GridFollower.terminal r a) := by
    rw [word]
    exact ⟨_,wr,tail⟩
  exact ⟨wr,run,⟨⟨_,run⟩,adm.2⟩,member,task,support,bill,price,fun n => by
    rw [entire_local]; exact OriginalInlet.on_original r a n⟩

end APFOne.RemotePartition
#print axioms APFOne.RemotePartition.apertures_checked
#print axioms APFOne.RemotePartition.partition
#print axioms APFOne.RemotePartition.same_writer
#print axioms APFOne.RemotePartition.retained_service
