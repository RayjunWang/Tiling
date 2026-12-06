import Theorems.RectangleTilingsUnaryParkingChargeLedger
import Theorems.RectangleTilingsScheduledStreamPhase

/-! Parked sources may wait for their own exact collector slot. The
extension keeps the prior parking reserve and original source charge. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace StraightMovieBridge

variable {M : ℕ+} {movie : Fin 4}

def withLaterArrival (X : StraightMovieBridge M movie) (arrival : ℤ)
    (hLater : X.arrival ≤ arrival) (hPhase : X.arrival ≡ arrival [ZMOD (M : ℤ)]) :
    StraightMovieBridge M movie :=
  { X with
    arrival := arrival
    ordered := X.ordered.trans hLater
    phase := X.phase.trans hPhase }

theorem withLaterArrival_before (X : StraightMovieBridge M movie) (arrival cut : ℤ)
    (hLater : X.arrival ≤ arrival) (hPhase : X.arrival ≡ arrival [ZMOD (M : ℤ)])
    (hCut : cut ≤ X.arrival) :
    (X.withLaterArrival arrival hLater hPhase).cells.filter (fun u => u movie < cut) =
      X.cells.filter (fun u => u movie < cut) := by
  ext u
  rw [Finset.mem_filter, Finset.mem_filter, mem_cells_iff_interval, mem_cells_iff_interval]
  change ((X.outgoing.start ≤ u movie ∧ u movie < arrival + X.arrivalWidth ∧ _) ∧ u movie < cut) ↔
    ((X.outgoing.start ≤ u movie ∧ u movie < X.arrival + X.arrivalWidth ∧ _) ∧ u movie < cut)
  have hWidth : (0 : ℤ) ≤ X.arrivalWidth := Int.natCast_nonneg _
  constructor
  · rintro ⟨⟨hStart, _, hBase⟩, hTime⟩
    exact ⟨⟨hStart, by omega, hBase⟩, hTime⟩
  · rintro ⟨⟨hStart, _, hBase⟩, hTime⟩
    exact ⟨⟨hStart, by omega, hBase⟩, hTime⟩

end StraightMovieBridge

namespace FixedRunParking.UnaryParkingConnectors

open StraightMovieBridge

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}

theorem exists_uniform_parkedCollectorArrivals
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    : ∃ transverse : ℕ, 0 < transverse ∧
    ∀ {ι κ : Type}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth),
    ∀ (receive : CollectorPhaseGroup M → ℤ),
    (∀ group, finish ≤ receive group) →
    (∀ group, finish ≡ receive group [ZMOD (M : ℤ)]) →
    (∀ p ∈ I, ∀ j ≠ (source p).normal,
      (transverse : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j) →
    ∃ Y : ↥I → StraightMovieBridge M movie,
      (∀ p, (Y p).outgoing = (D.Y p).outgoing ∧ (Y p).arrivalWidth = D.finalWidth p ∧
        (Y p).arrival = receive ((source p.val).phaseGroup) ∧
        (Y p).incoming.phaseGroup = (source p.val).phaseGroup ∧
        (Y p).incoming.normalStart = (source p.val).normalStart ∧
        (Y p).incoming.normalLength = (source p.val).normalLength ∧
        FiniteRegionTiling P (Y p).cells ∧ finiteRegionCharge P (source p.val).movieCells +
          finiteRegionCharge P (Y p).incoming.movieCells = 0) ∧
      ((Finset.univ.biUnion fun p => (Y p).cells).filter (fun u => u movie < finish)) =
        (Finset.univ.biUnion fun p => (D.Y p).cells).filter (fun u => u movie < finish) := by
  obtain ⟨transverse, hTransverse, bridgeFill⟩ := StraightMovieBridge.exists_uniform_positive hP movie
  refine ⟨transverse, hTransverse, ?_⟩
  intro ι κ ambient I source J obstacle gap margin start finish R C hCount minWidth D receive hLater hPhase hSource
  have hArrive (p : ↥I) : (D.Y p).arrival = finish :=
    congrArg PeriodicMovieClip.start (D.parkedExact p)
  let Y (p : ↥I) :=
    (D.Y p).withLaterArrival (receive ((source p.val).phaseGroup))
      ((hArrive p).symm ▸ hLater ((source p.val).phaseGroup))
      ((hArrive p).symm ▸ hPhase ((source p.val).phaseGroup))
  have hOut (p : ↥I) : (Y p).outgoing = (D.Y p).outgoing := rfl
  have hW (p : ↥I) : (Y p).arrivalWidth = D.finalWidth p :=
    congrArg PeriodicMovieClip.width (D.parkedExact p)
  refine ⟨Y, ?_, ?_⟩
  · intro p
    have hN := D.parked_arrival_normalSupport p
    have hBounds : (Y p).incoming.phaseGroup = (source p.val).phaseGroup ∧
        (Y p).incoming.normalStart = (source p.val).normalStart ∧
        (Y p).incoming.normalLength = (source p.val).normalLength := hN
    have hC := (Y p).endpoint_charges_zero hP hM
    rw [hOut p, (D.exact_parked_charges hP hM p).1] at hC
    refine ⟨hOut p, hW p, rfl, hBounds.1, hBounds.2.1, hBounds.2.2, ?_, hC⟩
    apply bridgeFill M hM (Y p)
    rw [hOut p, D.departingExact p]
    intro j hj
    change (transverse : ℤ) ≤ (R.parked p.val).footprint.upper j - (R.parked p.val).footprint.lower j
    rw [R.parked_width p.val j]
    exact hSource p.val p.property j hj
  · rw [Finset.filter_biUnion, Finset.filter_biUnion]
    apply Finset.biUnion_congr rfl
    intro p _
    exact (D.Y p).withLaterArrival_before _ _ _ _ (hArrive p).symm.le

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth)


theorem exists_parkedCollectorArrivals
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    : ∃ transverse : ℕ, 0 < transverse ∧
    ∀ (receive : CollectorPhaseGroup M → ℤ),
    (∀ group, finish ≤ receive group) →
    (∀ group, finish ≡ receive group [ZMOD (M : ℤ)]) →
    (∀ p ∈ I, ∀ j ≠ (source p).normal,
      (transverse : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j) →
    ∃ Y : ↥I → StraightMovieBridge M movie,
      (∀ p, (Y p).outgoing = (D.Y p).outgoing ∧ (Y p).arrivalWidth = D.finalWidth p ∧
        (Y p).arrival = receive ((source p.val).phaseGroup) ∧
        (Y p).incoming.phaseGroup = (source p.val).phaseGroup ∧
        (Y p).incoming.normalStart = (source p.val).normalStart ∧
        (Y p).incoming.normalLength = (source p.val).normalLength ∧
        FiniteRegionTiling P (Y p).cells ∧ finiteRegionCharge P (source p.val).movieCells +
          finiteRegionCharge P (Y p).incoming.movieCells = 0) ∧
      ((Finset.univ.biUnion fun p => (Y p).cells).filter (fun u => u movie < finish)) =
        (Finset.univ.biUnion fun p => (D.Y p).cells).filter (fun u => u movie < finish) := by
  obtain ⟨transverse, hTransverse, build⟩ := exists_uniform_parkedCollectorArrivals (movie := movie) hP hM
  exact ⟨transverse, hTransverse, build D⟩

end FixedRunParking.UnaryParkingConnectors
end ContinuousRectangleTilings
