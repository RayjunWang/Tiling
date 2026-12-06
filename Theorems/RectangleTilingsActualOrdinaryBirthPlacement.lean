import Theorems.RectangleTilingsActualOrdinaryBirthDriver
import Theorems.RectangleTilingsCausalBirthPlacement
import Theorems.RectangleTilingsProtectedEventBirth

/-! Read the machine endpoint placement from the checked ordinary birth. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth

open ProjectedArray

variable {σ ι : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {B : HalfOpenLatticeBox 3} {V : EventInterval} {reverse : Bool} {events : ℕ}
    {compartments : MovieEndpointTag M events → HalfOpenLatticeBox 3} {event : Fin events}
    {mesh scale arrayGap width sourceBound arrayBound maxCuts reserve stationGuard : ℕ} {guard : ℤ}
    {physical : Finset (Site 4)} {stationary : Finset (Site 3)} {boxes : σ → HalfOpenLatticeBox 3}
    {exitKeys : Finset ι} {exitBoxes : ι → HalfOpenLatticeBox 3}
    (R : ActualOrdinaryBirth P M movie B V reverse compartments event mesh scale arrayGap width sourceBound
      arrayBound maxCuts reserve stationGuard guard physical stationary boxes exitKeys exitBoxes)

theorem bornFits_away_stationary {stock : Finset (Site 3)} (hStock : stock ⊆ stationary) :
    R.born.Fits (B.finsetCells \ stock) V.width := by
  let W := V.movieOriented (!reverse)
  let U := if reverse then reflectRegion movie 0 physical else physical
  let mask := U ∩ extrudedRegion movie W.lower W.width B.finsetCells
  let columns := extrudedRegion movie W.lower W.width stationary
  let ports := Finset.univ.biUnion (fun p => (R.sources.orientedParkingClip p).movieCells)
  have hStage : PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) R.born
      ((mask ∪ columns) ∪ ports) W.lower W.width := R.positive
  rw [show (mask ∪ columns) ∪ ports = (mask ∪ ports) ∪ columns by ac_rfl] at hStage
  have hStrict (p : ArrayCarrier P) (hp : p ∈ R.born.carriers) : R.born.height p < W.width := by
    rw [V.movieOriented_width]
    exact R.strict p hp
  have hFit := hStage.outputFits_away_reservedColumns hStrict
  intro p hp
  have h := hFit p hp
  refine ⟨h.1.trans_eq (V.movieOriented_width (!reverse)), ?_⟩
  exact h.2.trans (Finset.sdiff_subset_sdiff Finset.Subset.rfl hStock)

theorem exists_birthPlacement
    (hPeriod : (M : ℕ) ∣ V.width) :
    let A := if reverse then R.born.waitingDual M else R.born
    ∃ X : EndpointArrayPlacement compartments reverse arrayGap A,
      ∀ p ∈ A.carriers, (X.tag p).1 = some event := by
  have hFit : R.born.Fits B.finsetCells V.width := by
    simpa only [EventInterval.movieOriented_width] using R.positive.outputFits
  exact R.catalogue.exists_birthPlacement event reverse V R.cut R.owner R.height_at_cut hFit hPeriod

end ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth
