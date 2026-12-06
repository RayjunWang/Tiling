import Theorems.RectangleTilingsOutsideCellParkingMask
import Theorems.RectangleTilingsUnaryParkedCollectorArrivals

/-! The positive local parking collar keeps its exact reserve when the
same parked lanes extend to the outside edge. -/

set_option autoImplicit false
set_option maxHeartbeats 6300000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open scoped Classical

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {A : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie A I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (E : UnaryParkingConnectors (P := P) R C hCount finish minWidth)
  (later : ℤ) (hTime : finish ≤ later) (hPhase : finish ≡ later [ZMOD (M : ℤ)])

private theorem arrival_eq (p : ↥I) : (E.Y p).arrival = finish :=
  congrArg PeriodicMovieClip.start (E.parkedExact p)

def laterBridge (p : ↥I) : StraightMovieBridge M movie :=
  (E.Y p).withLaterArrival later ((E.arrival_eq p).symm ▸ hTime) ((E.arrival_eq p).symm ▸ hPhase)

theorem laterBridge_clip (p : ↥I) :
    (E.laterBridge later hTime hPhase p).cells.filter (fun u => u movie < finish) =
      (E.Y p).cells.filter (fun u => u movie < finish) := by
  unfold laterBridge
  exact (E.Y p).withLaterArrival_before _ _ _ _ (E.arrival_eq p).symm.le

def extendArrival (hPositive : ∀ p, FiniteRegionTiling P (E.laterBridge later hTime hPhase p).cells) :
    UnaryParkingConnectors (P := P) R C hCount later minWidth where
  before := E.before
  after := E.after
  finalWidth := E.finalWidth
  widths := E.widths
  slotWidth := E.slotWidth
  pairPeriod := E.pairPeriod
  X := E.X
  Y := E.laterBridge later hTime hPhase
  sourceExact := E.sourceExact
  arrivalExact := E.arrivalExact
  departingExact := E.departingExact
  parkedExact p := by
    have hw : (E.Y p).arrivalWidth = E.finalWidth p := congrArg PeriodicMovieClip.width (E.parkedExact p)
    change (E.Y p).outgoing.atFace later (E.Y p).arrivalWidth = (R.parked p.val).atFace later (E.finalWidth p)
    rw [hw]
    exact congrArg (fun S => S.atFace later (E.finalWidth p)) (E.parkedExact p)
  afterCut := E.afterCut
  beforeCut := E.beforeCut
  finalCut := fun _ => hTime
  Xpositive := E.Xpositive
  Ypositive := hPositive

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

open scoped Classical

variable {κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  {T : LiteralMoviePorts M movie face upper countBound forward U}
  {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
  {W : EventInterval} {gap margin minWidth slotNeed : ℕ}
  (Q : OrientedUnaryParkingPlan (P := P) T A J obstacle W W.upper gap margin minWidth slotNeed)
  (later : ℤ) (hTime : W.upper ≤ later) (hPhase : W.upper ≡ later [ZMOD (M : ℤ)])
  (hPositive : ∀ p, FiniteRegionTiling P (Q.steps.laterBridge later hTime hPhase p).cells)

def extendArrival : OrientedUnaryParkingPlan (P := P) T A J obstacle W later gap margin minWidth slotNeed where
  parking := Q.parking
  chronology := Q.chronology
  count := Q.count
  steps := Q.steps.extendArrival later hTime hPhase hPositive
  slot_width := Q.slot_width
  source_end := Q.source_end

theorem extendArrival_window :
    (Q.extendArrival later hTime hPhase hPositive).bridgeCells.filter (fun u => W.lower ≤ u movie ∧ u movie < W.upper) =
      Q.steps.literalBridgeCells.filter (fun u => W.lower ≤ u movie ∧ u movie < W.upper) := by
  have hre (p : ↥(Finset.univ : Finset (Fin T.count))) (u : Site 4) (hu : u movie < W.upper) :
      u ∈ (Q.steps.laterBridge later hTime hPhase p).cells ↔ u ∈ (Q.steps.Y p).cells := by
    have h := Finset.ext_iff.mp (Q.steps.laterBridge_clip later hTime hPhase p) u
    simpa only [Finset.mem_filter, hu, and_true] using h
  ext u
  simp only [bridgeCells, FixedRunParking.UnaryParkingConnectors.literalBridgeCells,
    extendArrival, FixedRunParking.UnaryParkingConnectors.extendArrival,
    Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion]
  by_cases hu : u movie < W.upper
  · simp only [hu, and_true, hre _ _ hu]
  · simp only [hu, and_false]

theorem exists_uniform_extendArrival_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ transverse : ℕ, 0 < transverse ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
      {κ : Type} {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
      {T : LiteralMoviePorts M movie face upper countBound forward U}
      {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
      {W : EventInterval} {gap margin minWidth slotNeed : ℕ}
      (Q : OrientedUnaryParkingPlan (P := P) T A J obstacle W W.upper gap margin minWidth slotNeed)
      (later : ℤ) (hTime : W.upper ≤ later) (hPhase : W.upper ≡ later [ZMOD (M : ℤ)]),
    (∀ p j, j ≠ (T.orientedParkingClip p).normal →
      (transverse : ℤ) ≤ (T.orientedParkingClip p).footprint.upper j - (T.orientedParkingClip p).footprint.lower j) →
    ∀ p, FiniteRegionTiling P (Q.steps.laterBridge later hTime hPhase p).cells := by
  obtain ⟨transverse, hTransverse, fill⟩ := StraightMovieBridge.exists_uniform_positive hP movie
  refine ⟨transverse, hTransverse, ?_⟩
  intro M hM κ face upper countBound forward U T A J obstacle W gap margin minWidth slotNeed Q later hTime hPhase hWidth p
  apply fill M hM
  change ∀ j ≠ (Q.steps.Y p).outgoing.normal, (transverse : ℤ) ≤
    (Q.steps.Y p).outgoing.footprint.upper j - (Q.steps.Y p).outgoing.footprint.lower j
  rw [Q.steps.departingExact p]
  intro j hj
  change (transverse : ℤ) ≤ (Q.parking.parked p.val).footprint.upper j - (Q.parking.parked p.val).footprint.lower j
  rw [Q.parking.parked_width p.val j]
  exact hWidth p.val j hj

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan
