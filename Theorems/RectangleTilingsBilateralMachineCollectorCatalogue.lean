import Theorems.RectangleTilingsMachineCollectorSourceGeometry

/-! The real shared machine and its actual bilateral parking choice supply
both spatial collector faces. Far endpoints follow from the fixed machine
room span and late ambient width; no original normal interval is moved. -/

set_option autoImplicit false
set_option maxHeartbeats 7500000
noncomputable section
namespace ContinuousRectangleTilings.ProjectedArray
open scoped Classical

theorem BilateralMachineUnaryParking.collector_faceCatalogues
    {ι κ : Type} {M : ℕ+} {movie : Fin 4} {events : ℕ}
    {ambient : HalfOpenLatticeBox 4} {I : Finset ι} {old : ι → HalfOpenLatticeBox 3}
    {side width depth insideMargin outsideMargin gridGuard : ℕ}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox ambient movie) I old
      side width depth insideMargin outsideMargin gridGuard)
    {P : Finset (Box 4)} {scale : ℕ} {A B : ArrayBoundary P movie scale}
    {start : ℤ} {H middle collar center leftUpper rightUpper leftBound rightBound : ℕ}
    (X : FixedOutsideSplitArrayMachine P M movie scale G.machine A B start H middle)
    (Q : MachineRecodingTiming M start H middle collar center)
    (S : LiteralMoviePorts M movie (start + (H : ℤ)) leftUpper leftBound true X.forward)
    (T : LiteralMoviePorts M movie (start + ((H + middle : ℕ) : ℤ)) rightUpper rightBound false X.backward)
    (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3) (gap margin minWidth slotNeed : ℕ)
    (plan : BilateralMachineUnaryParking (P := P) Q S T (projectedLatticeBox ambient movie)
      J obstacle gap margin minWidth slotNeed)
    (cutoff minimum pad rawBound oldBound guard sourceMinimum : ℕ)
    (hGap : guard ≤ gap) (hMargin : guard ≤ margin)
    (hEarly : max cutoff (pad + (M : ℕ)) ≤ outsideMargin)
    (hFloor : max cutoff minimum ≤ sourceMinimum)
    (hUpperS : leftUpper ≤ min rawBound oldBound) (hUpperT : rightUpper ≤ min rawBound oldBound)
    (hWidthsS : ∀ p j, j ≠ S.normal p → (sourceMinimum : ℤ) ≤ (S.box p).upper j - (S.box p).lower j)
    (hWidthsT : ∀ p j, j ≠ T.normal p → (sourceMinimum : ℤ) ≤ (T.box p).upper j - (T.box p).lower j)
    (hAmbient : ∀ j, ((max (((M : ℕ) + 1) * width) depth + guard + guard : ℕ) : ℤ) ≤
      (projectedLatticeBox ambient movie).upper j - (projectedLatticeBox ambient movie).lower j) :
    CollectorSpatialCatalogue M movie (projectedLatticeBox ambient movie) Finset.univ plan.left.parked
      J obstacle cutoff minimum pad rawBound oldBound guard ∧
    CollectorSpatialCatalogue M movie (projectedLatticeBox ambient movie) Finset.univ plan.right.parked
      J obstacle cutoff minimum pad rawBound oldBound guard ∧
    (∀ p q, (plan.left.parked p).footprint.SeparatedBy (plan.right.parked q).footprint (guard : ℤ)) := by
  obtain ⟨hBS, hBT, hWS, hWT⟩ := X.literal_collector_normal_geometry G S T cutoff pad hEarly
  exact ⟨S.fixedParking_collector_spatialCatalogue (projectedLatticeBox ambient movie) J obstacle gap margin
      plan.left cutoff minimum pad rawBound oldBound guard (max (((M : ℕ) + 1) * width) depth)
      sourceMinimum hGap hMargin hFloor hUpperS hWidthsS hWS hBS hAmbient,
    T.fixedParking_collector_spatialCatalogue (projectedLatticeBox ambient movie) J obstacle gap margin
      plan.right cutoff minimum pad rawBound oldBound guard (max (((M : ℕ) + 1) * width) depth)
      sourceMinimum hGap hMargin hFloor hUpperT hWidthsT hWT hBT hAmbient,
    fun p q => (plan.separated p q).lower_gap (Int.ofNat_le.mpr hGap)⟩

end ContinuousRectangleTilings.ProjectedArray
