import Theorems.RectangleTilingsFixedArrayEnds
import Theorems.RectangleTilingsPhysicalArrayUpdates
import Theorems.RectangleTilingsCommonTransportBlocks

/-! Original upward updates in a period-sided array room. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open BoundedHoleSchedule

variable {P : Finset (Box 4)}

/-- The update room is filled with the projected originals around the
actual fixed tracks, and the original tile of every track fills its
individual positive height increment. Taking all increments zero gives
a waiting room over the same physical array footprints. -/
theorem TwoAxisCondition.exists_periodicRoom_arrayUpdates_four
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ scale : ℕ, minimum ≤ scale → ∀ maxCount : ℕ, ∃ gap room : ℕ,
        ∀ (B : HalfOpenLatticeBox 3) (A : ArrayBoundary P movie scale)
          (inc : ArrayCarrier P → ℕ) (start : ℤ) (height : ℕ),
        (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
        (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
        A.carriers.card ≤ maxCount →
        (∀ p ∈ A.carriers, ∀ j,
          B.lower j + (gap : ℤ) ≤ (arrayFootprint movie (A.atom p) scale).lower j ∧
          (arrayFootprint movie (A.atom p) scale).upper j + (gap : ℤ) ≤ B.upper j) →
        ((A.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
          (arrayFootprint movie (A.atom p) scale).SeparatedBy
            (arrayFootprint movie (A.atom q) scale) (gap : ℤ)) →
        (M : ℕ) ∣ height →
        (∀ p ∈ A.carriers, A.height p + inc p ≤ height) →
        (∀ p ∈ A.carriers, (p.1.val movie : ℕ) ∣ inc p) →
        PositiveArrayStage B.finsetCells A (A.upwardBy inc) ∅ start height := by
  let Q := ContinuousRectangleTilings.deleteAxisPalette P movie
  have hQ := hP.deleteAxisPalette movie
  obtain ⟨D, hD, fill⟩ := hQ.exists_boundedPhysicalHoleFiller_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  have hMQ (R : Box 3) (hR : R ∈ Q) (j : Fin 3) : (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hR
    exact hM S hS (movie.succAbove j)
  obtain ⟨minimum, hMin, fill⟩ := fill M hMQ hDM
  refine ⟨minimum, hMin, fun scale hScale count => ?_⟩
  obtain ⟨margin, sep, room, fill⟩ := fill count (scale * (M : ℕ))
  let gap := max margin sep
  refine ⟨gap, room, ?_⟩
  intro B A inc start H hB hPeriod hCount hMargin hSep hH hFit hInc
  let depth := (B.upper 0 - B.lower 0).toNat
  let foot (p : ArrayCarrier P) := arrayFootprint movie (A.atom p) scale
  let blocked := A.carriers.biUnion fun p => (foot p).finsetCells
  have hOrder (j : Fin 3) : B.lower j ≤ B.upper j := by
    have h := (Int.natCast_nonneg room).trans (hB j)
    omega
  have hDepth : (depth : ℤ) = B.upper 0 - B.lower 0 :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hOrder 0))
  have hExact : tailPrismBox (B.lower 0) depth (tailLatticeBox B) = B := by
    rw [tailPrismBox_tailLatticeBox]
    have hEnd : B.lower 0 + (depth : ℤ) = B.upper 0 := by omega
    rw [hEnd, HalfOpenLatticeBox.axisSlab_eq_self]
  have hThin (p : ArrayCarrier P) (j : Fin 3) : (minimum : ℤ) ≤ (foot p).upper j - (foot p).lower j := by
    change _ ≤ (arrayFootprint movie (A.atom p) scale).upper j - _
    rw [arrayFootprint_width]
    have h := Nat.mul_le_mul_left scale (deleteAxisBox movie (A.atom p).tile.val j).pos
    exact Int.ofNat_le.mpr (hScale.trans (by simpa only [Nat.mul_one] using h))
  have hWide (p : ArrayCarrier P) (j : Fin 3) : (foot p).upper j - (foot p).lower j ≤ (scale * (M : ℕ) : ℕ) := by
    change (arrayFootprint movie (A.atom p) scale).upper j - _ ≤ _
    rw [arrayFootprint_width]
    exact Int.ofNat_le.mpr (Nat.mul_le_mul_left scale
      (Nat.le_of_dvd M.pos (hM p.1.val p.1.property (movie.succAbove j))))
  have hNest (p : ArrayCarrier P) (hp : p ∈ A.carriers) : (foot p).IsNestedIn B := by
    intro j
    have h : B.lower j + (gap : ℤ) ≤ (foot p).lower j ∧ (foot p).upper j + (gap : ℤ) ≤ B.upper j :=
      hMargin p hp j
    have ht := (Int.natCast_nonneg minimum).trans (hThin p j)
    have hg := Int.natCast_nonneg gap
    exact ⟨by omega, by omega, by omega⟩
  have hGeometry : Geometry minimum (scale * (M : ℕ)) margin (sep : ℤ)
      (B.lower 0) depth (tailLatticeBox B) A.carriers foot := by
    refine ⟨?_, fun p _ j => hThin p j, fun p _ j => hWide p j, ?_, ?_, ?_⟩
    · rw [hExact]
      exact hNest
    · intro p hp j
      rw [hExact]
      right
      have h : B.lower j + (gap : ℤ) ≤ (foot p).lower j := (hMargin p hp j).1
      have hg : (margin : ℤ) ≤ gap := Int.ofNat_le.mpr (le_max_left _ _)
      omega
    · intro p hp j
      rw [hExact]
      right
      have h : (foot p).upper j + (gap : ℤ) ≤ B.upper j := (hMargin p hp j).2
      have hg : (margin : ℤ) ≤ gap := Int.ofNat_le.mpr (le_max_left _ _)
      omega
    · intro p hp q hq he
      have hg : (sep : ℤ) ≤ gap := Int.ofNat_le.mpr (le_max_right _ _)
      obtain ⟨j, hj⟩ := hSep hp hq he
      change (foot p).upper j + (gap : ℤ) ≤ (foot q).lower j ∨
        (foot q).upper j + (gap : ℤ) ≤ (foot p).lower j at hj
      refine ⟨j, ?_⟩
      exact hj.imp (fun h => by omega) (fun h => by omega)
  have hBlockSub : blocked ⊆ B.finsetCells := Finset.biUnion_subset.mpr (fun p hp => (hNest p hp).finsetCells_subset)
  have hZ : finiteRegionCharge Q (B.finsetCells \ blocked) = 0 := by
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hBlockSub,
      hQ.finiteRegionCharge_periodicSide_three M hMQ B hOrder 0 (hPeriod 0)]
    have hBlock : finiteRegionCharge Q blocked = 0 :=
      (FiniteRegionTiling.biUnion A.carriers (fun p => (foot p).finsetCells) A.disjoint
        (fun p _ => arrayFootprint_positive movie (A.atom p) scale)).charge_eq_zero
    rw [hBlock, sub_zero]
  have hHeight : room ≤ depth := Int.ofNat_le.mp (hDepth.symm ▸ hB 0)
  have hFill := fill (tailLatticeBox B) A.carriers foot (B.lower 0) depth
    (fun j => hB j.succ) hHeight hCount hGeometry
  rw [tailPrismCells_box, hExact] at hFill
  have hFree := hFill hZ
  have hEmpty : extrudedRegion movie start H (∅ : Finset (Site 3)) = ∅ := by
    ext u
    simp [mem_extrudedRegion]
  rw [← hEmpty]
  apply upwardWithPhysicalBackground_positive A inc (M : ℕ) H start B.finsetCells ∅ (Finset.empty_subset _)
    (fun R hR => hM R hR movie) hH hFit hInc
  · intro p hp
    simpa using (hNest p hp).finsetCells_subset
  · simpa only [Finset.sdiff_empty] using hFree

end ContinuousRectangleTilings.ProjectedArray

