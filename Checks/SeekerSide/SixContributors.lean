import RemoteDonor

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.OccupiedFlight APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
namespace APFOne.SixContributors

abbrev Addr := V3 × V3

def address (i : Fin 6) : Addr := RemotePartition.apertures[i.val]'(by have h := i.isLt; exact h)
def raw (r : Bool) : JField := PrewriteReference.response (1,1) (1,1) r
def cell (r : Bool) (i : Fin 6) : JField := fun p q => if (p,q) = address i then raw r p q else zeroJ
def read (F : JField) := gainPair false (RemoteTransport.gather F site site)
/-- The opposed corners of the donor's actual grid pair filter. -/
def pair (x y u v : ℤ) : TwoWays.Joint2 := (⟨0,0,x,y⟩,⟨u,v,0,0⟩)

def projected (r : Bool) : Fin 6 → TwoWays.Joint2 :=
  if r then ![pair 0 (-2) 0 0, zeroJ, pair 2 0 0 0, pair 0 0 0 2, zeroJ, pair 0 0 (-2) 0]
  else ![zeroJ, pair 2 0 0 0, pair 0 (-2) 0 0, pair 0 0 (-2) 0, pair 0 0 0 2, zeroJ]

def required := CornerScalar.joint (2,-2) TwoWays.singlet

theorem source_field (r a : Bool) : (WriterBoundary.arrival r a).1.2 = raw r := by cases r <;> rfl

/-- Each entry is computed from the physical field and all six native ticks. -/
theorem singleton (r : Bool) (i : Fin 6) : read (cell r i) = projected r i := by
  cases r <;> fin_cases i <;> decide +kernel

def masked (r : Bool) (ks : List (Fin 6)) : JField := fun p q =>
  if (p,q) ∈ ks.map address then raw r p q else zeroJ

def indices (s : Fin 6 → Bool) := (List.finRange 6).filter s

private theorem separate : Function.Injective address := by
  change ∀ i j : Fin 6, address i = address j → i = j
  decide +kernel

private theorem left_zero (j : TwoWays.Joint2) : TwoWays.jadd zeroJ j = j := by
  apply Prod.ext <;> apply Num4.ext <;> simp [TwoWays.jadd,zeroJ,nadd]
private theorem right_zero (j : TwoWays.Joint2) : TwoWays.jadd j zeroJ = j := by
  apply Prod.ext <;> apply Num4.ext <;> simp [TwoWays.jadd,zeroJ,nadd]

private theorem split_cell (r : Bool) (k : Fin 6) (ks : List (Fin 6)) (fresh : k ∉ ks) :
    masked r (k :: ks) = WriterBoundary.addField (cell r k) (masked r ks) := by
  funext p q
  by_cases eq : (p,q) = address k
  · have absent : (p,q) ∉ ks.map address := by
      rintro h
      obtain ⟨i,hi,e⟩ := List.mem_map.mp h
      exact fresh (separate (e.trans eq) ▸ hi)
    simp [masked,cell,WriterBoundary.addField,eq,eq ▸ absent,right_zero]
  · simp [masked,cell,WriterBoundary.addField,eq,left_zero]

private theorem tick_add (k : Fin 3) (F G : JField) :
    tickFirst k (WriterBoundary.addField F G) = WriterBoundary.addField (tickFirst k F) (tickFirst k G) ∧
    tickSecond k (WriterBoundary.addField F G) = WriterBoundary.addField (tickSecond k F) (tickSecond k G) := by
  constructor <;> funext p q <;> apply Prod.ext <;> apply Num4.ext <;>
    simp [WriterBoundary.addField,TwoWays.jadd,nadd,tickFirst,tickSecond,swapJ,MarkGrid.tickField,MarkWorld.relay] <;> ring

private theorem gather_add (F G : JField) :
    read (WriterBoundary.addField F G) = TwoWays.jadd (read F) (read G) := by
  change gainPair false (tickSecond 0 (tickSecond 2 (tickSecond 1
    (tickFirst 0 (tickFirst 2 (tickFirst 1 (WriterBoundary.addField F G)))))) site site) = _
  rw [(tick_add 1 F G).1,(tick_add 2 _ _).1,(tick_add 0 _ _).1,
    (tick_add 1 _ _).2,(tick_add 2 _ _).2,(tick_add 0 _ _).2]
  exact WriterBoundary.gain_add _ _ _

theorem sum_of_cells (r : Bool) (ks : List (Fin 6)) (unique : ks.Nodup) :
    read (masked r ks) = (ks.map (projected r)).foldr TwoWays.jadd zeroJ := by
  induction ks with
  | nil => cases r <;> decide +kernel
  | cons k ks ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    rw [split_cell _ _ _ fresh,gather_add,singleton,ih tail]
    rfl

def needs (r : Bool) (s : Fin 6 → Bool) : Prop :=
  if r then s 0 = true ∧ s 2 = true ∧ s 3 = true ∧ s 5 = true
  else s 1 = true ∧ s 2 = true ∧ s 3 = true ∧ s 4 = true

private theorem finite_check : ∀ r a b c d e f : Bool,
    let s : Fin 6 → Bool := ![a,b,c,d,e,f]
    ((indices s).map (projected r)).foldr TwoWays.jadd zeroJ = required ↔ needs r s := by
  unfold needs
  decide +kernel

/-- A whole-cell selection gives the exact original donor cut iff its four
    route-specific contributing cells are present. The other two are optional. -/
theorem exact_on_route (r : Bool) (s : Fin 6 → Bool) :
    read (masked r (indices s)) = required ↔ needs r s := by
  have all : (List.finRange 6).Nodup := by decide +kernel
  rw [sum_of_cells r (indices s) (all.filter s)]
  have expand : (![s 0,s 1,s 2,s 3,s 4,s 5] : Fin 6 → Bool) = s := by
    funext i; fin_cases i <;> rfl
  simpa only [expand] using finite_check r (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)

/-- The full six-cell set is the unique fixed subset that supplies both
    original opposed pairs to the unchanged gather and writer. -/
theorem both_routes (s : Fin 6 → Bool) :
    (∀ r, read (masked r (indices s)) = required) ↔ ∀ i, s i = true := by
  constructor
  · intro h
    obtain ⟨a2,a3,a4,a5⟩ := (exact_on_route false s).mp (h false)
    obtain ⟨a1,_,_,a6⟩ := (exact_on_route true s).mp (h true)
    intro i
    fin_cases i <;> assumption
  · intro h r
    apply (exact_on_route _ _).mpr
    cases r <;> exact ⟨h _,h _,h _,h _⟩

/-- The donor executes all six original ticks. Its actual
    next write reaches the original entire cut exactly on the classified masks. -/
theorem original_writer (r : Bool) (s : Fin 6 → Bool) (m : ReferenceEmitter.Marks) :
    let F := masked r (indices s)
    let y := LoadedInlet.blank m (RemoteTransport.gather F)
    Executes step RemoteDonor.collect (LoadedInlet.blank m F) y ∧
      (step gTwo gTwo (writer site) y (RemoteDonor.cut (1,1) m) ↔ needs r s) := by
  dsimp only
  refine ⟨RemoteDonor.collect_run _ _,?_⟩
  constructor
  · intro yes
    apply (exact_on_route r s).mp
    have loc := congrArg (fun z : St gTwo => z.1.2 site site)
      ((WriterBoundary.writer_rule site _ _).mp yes).2
    change CornerScalar.joint (2,-2) (onlyAtJ site site TwoWays.singlet site site) =
      onlyAtJ site site (read (masked r (indices s))) site site at loc
    simpa only [onlyAtJ,true_and,if_true,required] using loc.symm
  · intro ok
    exact ScaledService.writes_from_field site _ (2,-2) (by decide)
      ((exact_on_route r s).mpr ok) m

end APFOne.SixContributors
#print axioms APFOne.SixContributors.source_field
#print axioms APFOne.SixContributors.singleton
#print axioms APFOne.SixContributors.sum_of_cells
#print axioms APFOne.SixContributors.exact_on_route
#print axioms APFOne.SixContributors.both_routes
#print axioms APFOne.SixContributors.original_writer
