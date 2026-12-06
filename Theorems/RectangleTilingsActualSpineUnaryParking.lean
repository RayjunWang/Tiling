import Theorems.RectangleTilingsUniformProjectedPhaseSpine
import Theorems.RectangleTilingsPositiveSpineUnaryParking

/-! Reuse the chosen projected geometry on the moving source, its parked
destination, and the same continuing boxes reserved before projection. -/

set_option autoImplicit false
set_option maxHeartbeats 7600000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open scoped Classical

variable {ι κ ρ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish arrival : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}

theorem tile_of_actualPositivePhaseSpine
    (hP : TwoAxisCondition P) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (D : UnaryParkingConnectors (P := P) R C hCount arrival minWidth) (p : ↥I)
    {pad : ℕ} (window : SelectedLiteralPhaseWindow ambient (source p.val).phaseGroup pad)
    (gridMesh growth count : ℕ) (basePhase : Site 3) (physical : Finset (Site 3))
    (E : ι → HalfOpenLatticeBox 3) (K : Finset ρ) (F : ρ → HalfOpenLatticeBox 3)
    (bySource : Bool → ρ) (byContinuing : ι → ρ) :
    let slot := C.cell (unaryOrder I p.val)
    let axis := (source p.val).normal
    let eMovie := phaseMovieFirstEquiv movie axis
    let f := phaseLateralEquiv movie axis eMovie (phaseMovieFirstEquiv_spec movie axis)
    let e := phaseNativeFirstEquiv axis f
    let A := ambient.reindex e
    let live := I.erase p.val
    let rawRod := fun q => (R.state (unaryOrder I) (unaryOrder I p.val) q).footprint
    let raw := live.biUnion (fun q => (rawRod q).finsetCells)
    let outside := live.biUnion (fun q => (E q).finsetCells)
    let Q := deleteAxisPalette P movie
    Nonempty (ActualPositivePhaseSpine (reindexPalette e Q) A window.start window.finish M gridMesh
      (fun j => basePhase (e j)) (reindexRegion e physical) (reindexRegion e outside) K F count (1 + growth)) →
    finiteRegionCharge Q (ambient.finsetCells \ physical) = 0 →
    0 < slot.width →
    (∀ b : Bool, bySource b ∈ K ∧ F (bySource b) =
      ((if b then (R.parked p.val).footprint else (source p.val).footprint).reindex e)) →
    (∀ q ∈ live, byContinuing q ∈ K ∧ F (byContinuing q) = (E q).reindex e ∧ (rawRod q).IsNestedIn (E q)) →
    (∀ {μ : Type} (N : Finset μ) (W : μ → HalfOpenLatticeBox 3),
      NativeSlotGeometry D p window gridMesh growth basePhase physical N W →
      FiniteRegionTiling Q (((phaseCapCells ambient axis window.start window.finish ∪
        N.biUnion (fun i => (W i).finsetCells)) \ physical) \ outside) →
      FiniteRegionTiling P (extrudedRegion movie slot.lower slot.width (ambient.finsetCells \ (physical ∪ raw)) \
        ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells))) →
    FiniteRegionTiling P (extrudedRegion movie slot.lower slot.width (ambient.finsetCells \ (physical ∪ raw)) \
      ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells)) := by
  intro slot axis eMovie f e A live rawRod raw outside Q H hZero hHeight hSource hContinuing close
  obtain ⟨H⟩ := H
  letI : Fintype H.key := H.finite
  apply tile_of_positivePhaseSpine hP hM D p window gridMesh growth basePhase physical E H.W
    H.positive hZero hHeight _ _ close
  · intro b i
    obtain ⟨hMem, hEq⟩ := hSource b
    rw [← hEq]
    have h := (H.clearance (bySource b) hMem i).symm
    exact h.weaken_gap (by have hn := Int.natCast_nonneg growth; push_cast at *; omega)
  · intro q hq i
    obtain ⟨hMem, hEq, hn⟩ := hContinuing q hq
    have h := (H.clearance (byContinuing q) hMem i).symm
    rw [hEq] at h
    exact h.mono_endpoints (fun j => ⟨((hn.reindex e) j).1, ((hn.reindex e) j).2.2⟩)

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

