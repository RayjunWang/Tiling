import Theorems.RectangleTilingsRegisteredLiteralMachineCollars
import Theorems.RectangleTilingsWallPhaseMachineHold

/-! Transfer positive collar solvers to the same actual full bridges used
by the center. The zero-source alternative uses the guarded array hold. -/

set_option autoImplicit false
set_option maxHeartbeats 7200000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray StraightMovieBridge
open scoped Classical

private theorem width_end (Q : EventInterval) : Q.lower + (Q.width : ℤ) = Q.upper := by
  rw [Q.width_cast]
  ring

/-- A positive collar in the inward clock fills the identical residual
with the actual long bridges. A backward collar is read in ambient time. -/
theorem FiniteRegionTiling.tile_collar_with_actual_arrivals
    {P : Finset (Box 4)} {movie : Fin 4} (Q : EventInterval) (forward : Bool)
    (free foreign : Finset (Site 3)) (before after : Finset (Site 4))
    (original actual : Finset (Site 4))
    (hFirst : before = if forward then original else reflectRegion movie 0 original)
    (hBefore : let old := if forward then after else reflectRegion movie 0 after
      let window := fun u : Site 4 => if forward then u movie < Q.upper else Q.lower ≤ u movie
      old.filter window = actual.filter window)
    (hTile : FiniteRegionTiling P
      (extrudedRegion movie (Q.movieOriented forward).lower Q.width free \
        (extrudedRegion movie (Q.movieOriented forward).lower Q.width foreign ∪ (original ∪ after)))) :
    FiniteRegionTiling P (extrudedRegion movie Q.lower Q.width free \
      (extrudedRegion movie Q.lower Q.width foreign ∪ (before ∪ actual))) := by
  let columns := extrudedRegion movie Q.lower Q.width foreign
  have hTileAmbient : FiniteRegionTiling P (extrudedRegion movie Q.lower Q.width free \
      (columns ∪ (before ∪ (if forward then after else reflectRegion movie 0 after)))) := by
    cases forward
    · simp only [Bool.false_eq_true, if_false] at hFirst ⊢
      apply tile_collar_unreflect movie Q free
      simp only [reflectRegion_union, reflectRegion_involutive, hFirst, columns, reflectRegion_movie_extruded]
      have hStart : 0 - (Q.lower + (Q.width : ℤ)) = (Q.movieOriented false).lower := by
        rw [width_end]
        change 0 - Q.upper = -Q.upper
        ring
      rwa [hStart]
    · simpa only [columns, if_true, hFirst] using hTile
  let previous := if forward then after else reflectRegion movie 0 after
  have hFilter : previous.filter (fun u => Q.lower ≤ u movie ∧ u movie < Q.lower + (Q.width : ℤ)) =
      actual.filter (fun u => Q.lower ≤ u movie ∧ u movie < Q.lower + (Q.width : ℤ)) := by
    rw [width_end]
    ext u
    have hu := Finset.ext_iff.mp hBefore u
    cases forward <;> simp only [Bool.false_eq_true, if_false, if_true, Finset.mem_filter, previous] at hu ⊢ <;> tauto
  have hT : FiniteRegionTiling P (extrudedRegion movie Q.lower Q.width free \
      ((columns ∪ before) ∪ previous)) := by simpa only [Finset.union_assoc, previous] using hTileAmbient
  have h := hT.replace_reserve_with_same_movie_window movie Q.lower Q.width free columns before previous actual hFilter
  simpa only [Finset.union_assoc] using h

namespace ProjectedArray.PositiveArrayStage

/-- Read the projected column complement directly from a genuine hold. -/
theorem tile_unchanged_columns
    {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    {U : ArrayBoundary P movie scale} {base foreign : Finset (Site 3)} {start : ℤ} {height : ℕ}
    (h : PositiveArrayStage base U U (extrudedRegion movie start height foreign) start height) :
    FiniteRegionTiling P (extrudedRegion movie start height (base \ U.footprintSupport) \
      extrudedRegion movie start height foreign) := by
  have he := U.below_union_above_eq_full_support start height (fun p hp => (h.inputFits p hp).1)
  have ht := h.positive
  rw [he] at ht
  exact (by
    convert ht using 1
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union, mem_extrudedRegion]
    tauto)

end ProjectedArray.PositiveArrayStage

/-- The empty-port case follows by solving the actual guarded machine
room and adding the already tiled projected exterior. -/
theorem exists_uniform_positive_zeroPortMachineCollar_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ scale : ℕ, minimum ≤ scale → ∀ count : ℕ, ∃ roomGap roomFloor : ℕ,
    ∀ {room : HalfOpenLatticeBox 3} {A B : ArrayBoundary P movie scale} {start : ℤ} {H middle : ℕ}
      (X : FixedOutsideSplitArrayMachine P M movie scale room A B start H middle)
      (C bound space : ℕ) (guard : ℤ) (base foreign : Finset (Site 3)),
    GuardedExactArrayMachineData X C bound space count guard →
    roomGap ≤ space → (∀ j, (roomFloor : ℤ) ≤ room.upper j - room.lower j) →
    (∀ j, (M : ℤ) ∣ room.upper j - room.lower j) →
    foreign ⊆ base \ room.finsetCells → room.finsetCells ⊆ base →
    FiniteRegionTiling (deleteAxisPalette P movie) (base \ (foreign ∪ room.finsetCells)) →
    ∀ t : ℤ, ∀ height : ℕ, (M : ℕ) ∣ height → (M : ℕ) ≤ height →
    FiniteRegionTiling P (extrudedRegion movie t height (base \ X.parts.middleInput.footprintSupport) \
      extrudedRegion movie t height foreign) := by
  obtain ⟨D, hD, hold⟩ := exists_uniform_guardedMachine_zeroPortHold_four hP movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, hold⟩ := hold M hM hDM
  refine ⟨minimum, hMinimum, fun scale hScale count => ?_⟩
  obtain ⟨roomGap, roomFloor, hold⟩ := hold scale hScale count
  exact ⟨roomGap, roomFloor, fun X C bound space guard base foreign hGuard hGap hRoom hPhase hInside hRoomBase hOut
    t height hPeriod hHeight => (hold X C bound space guard base foreign hGuard hGap hRoom hPhase hInside hRoomBase
      hOut t height hPeriod hHeight).tile_unchanged_columns⟩

end ContinuousRectangleTilings
