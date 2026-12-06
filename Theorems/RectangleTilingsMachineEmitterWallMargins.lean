import Theorems.RectangleTilingsProtectedCapEventPorts
import Theorems.RectangleTilingsSharedMovieEndpointGrid
import Theorems.RectangleTilingsProtectedFixedOutsideArrayMachine
import Theorems.RectangleTilingsPhaseTerminalNormalMargins
import Theorems.RectangleTilingsLiteralMoviePortFootprintGuards

/-! The true machine room controls every projected source endpoint,
including the long periodic normal; no upper bound on that length is used. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section
namespace ContinuousRectangleTilings.ProjectedArray

namespace LiteralMoviePorts

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ} {face : ℤ}
  {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}

theorem projected_wallMargins_of_stage
    (S : LiteralMoviePorts M movie face upper bound forward U)
    {base room : HalfOpenLatticeBox 3} {start : ℤ} {height margin : ℕ}
    {input output : ArrayBoundary P movie scale}
    (stage : PositiveArrayStage room.finsetCells input output U start height)
    (hRoom : ∀ j, base.lower j + (margin : ℤ) ≤ room.lower j ∧
      room.upper j + (margin : ℤ) ≤ base.upper j) :
    ∀ p j, base.lower j + (margin : ℤ) ≤ (S.footprint p).lower j ∧
      (S.footprint p).upper j + (margin : ℤ) ≤ base.upper j := by
  intro p j
  have hn := S.footprint_nested_of_subset_slab room start height stage.reserveSubset p j
  have hw := hRoom j
  exact ⟨hw.1.trans hn.1, by omega⟩

theorem normalMargins_of_projected_buffer
    (S : LiteralMoviePorts M movie face upper bound forward U)
    (ambient : HalfOpenLatticeBox 4) (margin : ℕ)
    (hBuffer : ∀ p j, (projectedLatticeBox ambient movie).lower j + (margin : ℤ) ≤ (S.footprint p).lower j ∧
      (S.footprint p).upper j + (margin : ℤ) ≤ (projectedLatticeBox ambient movie).upper j) :
    ∀ p, let C := S.asPeriodicMovieClip p
      C.NormalWallMargins ambient margin ∧
      (margin : ℤ) ≤ C.normalStart - ambient.lower C.axis ∧
      (margin : ℤ) ≤ ambient.upper C.axis - (C.normalStart + (C.normalLength : ℤ)) := by
  intro p C
  have h := hBuffer p (S.clipNormal p)
  have hStop : C.normalStart + (C.normalLength : ℤ) = (S.footprint p).upper (S.clipNormal p) := by
    rw [C.normalLength_cast]
    change (S.footprint p).lower (S.clipNormal p) +
      ((S.footprint p).upper (S.clipNormal p) - (S.footprint p).lower (S.clipNormal p)) = _
    ring
  have hl : (margin : ℤ) ≤ C.normalStart - ambient.lower C.axis := by
    change (margin : ℤ) ≤ (S.footprint p).lower (S.clipNormal p) - ambient.lower (movie.succAbove (S.clipNormal p))
    change ambient.lower (movie.succAbove (S.clipNormal p)) + (margin : ℤ) ≤ _ ∧ _ at h
    omega
  have hu : (margin : ℤ) ≤ ambient.upper C.axis - (C.normalStart + (C.normalLength : ℤ)) := by
    rw [hStop]
    change (margin : ℤ) ≤ ambient.upper (movie.succAbove (S.clipNormal p)) - (S.footprint p).upper (S.clipNormal p)
    change _ ∧ (S.footprint p).upper (S.clipNormal p) + (margin : ℤ) ≤ ambient.upper (movie.succAbove (S.clipNormal p)) at h
    omega
  exact ⟨⟨Or.inr hl, Or.inr hu⟩, hl, hu⟩

end LiteralMoviePorts

theorem FixedOutsideSplitArrayMachine.literal_source_endpoints_in_sharedRoom
    {ι : Type} {M : ℕ+} {movie : Fin 4} {events : ℕ}
    {ambient : HalfOpenLatticeBox 4} {J : Finset ι} {obstacle : ι → HalfOpenLatticeBox 3}
    {side width depth margin outerMargin guard : ℕ}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox ambient movie) J obstacle
      side width depth margin outerMargin guard)
    {P : Finset (Box 4)} {scale : ℕ} {A B : ArrayBoundary P movie scale}
    {start : ℤ} {H mid upper bound upper' bound' : ℕ}
    (X : FixedOutsideSplitArrayMachine P M movie scale G.machine A B start H mid)
    (S : LiteralMoviePorts M movie (start + (H : ℤ)) upper bound true X.forward)
    (T : LiteralMoviePorts M movie (start + ((H + mid : ℕ) : ℤ)) upper' bound' false X.backward) :
    (∀ p j, (projectedLatticeBox ambient movie).lower j + (outerMargin : ℤ) ≤ (S.footprint p).lower j ∧
      (S.footprint p).upper j + (outerMargin : ℤ) ≤ (projectedLatticeBox ambient movie).upper j) ∧
    (∀ p j, (projectedLatticeBox ambient movie).lower j + (outerMargin : ℤ) ≤ (T.footprint p).lower j ∧
      (T.footprint p).upper j + (outerMargin : ℤ) ≤ (projectedLatticeBox ambient movie).upper j) ∧
    (∀ p, let C := S.asPeriodicMovieClip p
      C.NormalWallMargins ambient outerMargin ∧
      (outerMargin : ℤ) ≤ C.normalStart - ambient.lower C.axis ∧
      (outerMargin : ℤ) ≤ ambient.upper C.axis - (C.normalStart + (C.normalLength : ℤ))) ∧
    (∀ p, let C := T.asPeriodicMovieClip p
      C.NormalWallMargins ambient outerMargin ∧
      (outerMargin : ℤ) ≤ C.normalStart - ambient.lower C.axis ∧
      (outerMargin : ℤ) ≤ ambient.upper C.axis - (C.normalStart + (C.normalLength : ℤ))) ∧
    (∀ p, (M : ℕ) ≤ (S.asPeriodicMovieClip p).normalLength) ∧
    (∀ p, (M : ℕ) ≤ (T.asPeriodicMovieClip p).normalLength) := by
  have hs := S.projected_wallMargins_of_stage X.parts.birthStage G.wall
  have ht := T.projected_wallMargins_of_stage X.parts.deathStage G.wall
  exact ⟨hs, ht, S.normalMargins_of_projected_buffer ambient outerMargin hs,
    T.normalMargins_of_projected_buffer ambient outerMargin ht,
    S.one_period_le_normalLength, T.one_period_le_normalLength⟩

end ContinuousRectangleTilings.ProjectedArray
