import LoadedResult

set_option autoImplicit false
set_option maxRecDepth 50000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFMark.Inside (twoModulators firstOf secondOf)

namespace APFOne.TwoRoutes

/-- Exchange the two ways, both spatially and in the joint headings. -/
def exchanged (F : JField) : JField := fun p q => swapJ (F q p)

private theorem swap_twice (j : TwoWays.Joint2) : swapJ (swapJ j) = j := rfl

def negAmp (a : IndependentInlet.Amp) : IndependentInlet.Amp := (-a.1,-a.2)

def firstWayPackets (x : St gTwo) : JField :=
  IndependentInlet.emit (negAmp (IndependentInlet.amplitude (secondOf x.2)))
    (negAmp (IndependentInlet.amplitude (firstOf x.2)))

/-- A reflected pair of independently supplied amplitudes arrives at the
transposed joint. The sources carry separate amplitudes throughout. -/
theorem exchange_landed (a b : IndependentInlet.Amp) :
    swapJ (IndependentInlet.landed (negAmp b) (negAmp a)) = IndependentInlet.landed a b := by
  apply Prod.ext <;> apply Num4.ext <;>
    simp [IndependentInlet.landed,IndependentInlet.fromFirst,IndependentInlet.fromSecond,
      negAmp,TwoWays.jadd,nadd,swapJ] <;> ring

private theorem firstWay_empty (x : St gTwo) : firstWayPackets x site site = zeroJ :=
  (IndependentInlet.transport _ _).1

theorem firstWay_arrives (x : St gTwo) :
    swapJ (LoadedInlet.fly (firstWayPackets x) site site) =
      LoadedInlet.fly (IndependentInlet.packet x) site site := by
  unfold firstWayPackets IndependentInlet.packet
  rw [(IndependentInlet.transport _ _).2,(IndependentInlet.transport _ _).2,exchange_landed]

/-- Place one packet source on the second way and its independently
specified counterpart on the exchanged first way. -/
def splice (R C : JField) : JField := fun p q =>
  if p = site then R p q else if q = site then swapJ (C site p) else zeroJ

theorem splice_row (R C : JField) : splice R C site = R site := by
  funext q
  simp [splice]

theorem exchanged_splice_column (R C : JField)
    (hr : R site site = zeroJ) (hc : C site site = zeroJ) :
    exchanged (splice R C) site = C site := by
  funext p
  change swapJ (splice R C p site) = _
  by_cases h : p = site
  · subst p
    rw [splice_row,hr,hc]
    rfl
  · simp [splice,h,swap_twice]

def firstFly (F : JField) : JField := tickFirst 0 (tickFirst 2 (tickFirst 1 F))

/-- Both incoming arms are present at once. Their sole crossing is empty. -/
def common := splice (LoadedResult.sourceField false) (firstWayPackets (LoadedResult.ctrl true))

private theorem reference_empty : LoadedResult.sourceField false site site = zeroJ :=
  (IndependentInlet.transport _ _).1

theorem empty_cut : common site site = zeroJ := reference_empty

def flight : Bool → JField → JField
  | false => LoadedInlet.fly
  | true => firstFly

def out (b : Bool) : JField := flight b common

theorem out_eq (b : Bool) : flight b common = out b := rfl

private theorem same_row_after_tick {F G : JField} (p : V3) (k : Fin 3) (h : F p = G p) :
    tickSecond k F p = tickSecond k G p := by
  funext q
  simp only [tickSecond,h]

private theorem same_row_after_flight {F G : JField} (p : V3) (h : F p = G p) :
    LoadedInlet.fly F p = LoadedInlet.fly G p :=
  same_row_after_tick p 0 (same_row_after_tick p 2 (same_row_after_tick p 1 h))

theorem second_arrival (R C : JField) :
    LoadedInlet.fly (splice R C) site site = LoadedInlet.fly R site site :=
  congrFun (same_row_after_flight site (splice_row R C)) site

theorem first_arrival (R C : JField) (hr : R site site = zeroJ) (hc : C site site = zeroJ) :
    firstFly (splice R C) site site = swapJ (LoadedInlet.fly C site site) := by
  have atSite : exchanged (firstFly (splice R C)) site site =
      LoadedInlet.fly C site site := calc
    _ = LoadedInlet.fly (exchanged (splice R C)) site site := rfl
    _ = LoadedInlet.fly C site site :=
      congrFun (same_row_after_flight site (exchanged_splice_column R C hr hc)) site
  exact congrArg swapJ atSite

theorem arrival (b : Bool) :
    out b site site = LoadedInlet.fly (LoadedResult.sourceField b) site site := by
  cases b
  · exact second_arrival _ _
  · exact (first_arrival _ _ reference_empty (firstWay_empty _)).trans (firstWay_arrives _)

def route : Bool → Word Fr gTwo gTwo
  | false => SourceHandoff.ingress
  | true => liftGrid twoModulators
      (.cons (.tick1 (0,0)) (.cons (.tick1 (1,0)) (.cons (.tick1 (2,0)) (.nil _))))

theorem run_from (b : Bool) (marks : APFMark.Words.St twoModulators) (F : JField) :
    Executes step (route b) (LoadedInlet.blank marks F) (LoadedInlet.blank marks (flight b F)) := by
  cases b <;> exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem run (b : Bool) (marks : APFMark.Words.St twoModulators) :
    Executes step (route b) (LoadedInlet.blank marks common) (LoadedInlet.blank marks (out b)) :=
  run_from b marks common

theorem free (b : Bool) : charge (route b) = ∅ := by
  cases b
  · exact SourceHandoff.free
  · simp [route,liftGrid,charge,keptByFragments,keptFrag,TiedGrid.kf]

end APFOne.TwoRoutes
#print axioms APFOne.TwoRoutes.exchange_landed
#print axioms APFOne.TwoRoutes.second_arrival
#print axioms APFOne.TwoRoutes.first_arrival
#print axioms APFOne.TwoRoutes.run_from
#print axioms APFOne.TwoRoutes.empty_cut
#print axioms APFOne.TwoRoutes.arrival
#print axioms APFOne.TwoRoutes.run
#print axioms APFOne.TwoRoutes.free
