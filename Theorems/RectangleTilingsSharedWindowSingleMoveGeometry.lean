import Theorems.RectangleTilingsActualSingleMoveBlockGeometry

/-! The shared phase is selected from the two literal endpoint windows
before any active stationary catalogue. Compatible actual connected
W/E unions then produce complete one-move block geometry, with no
assumed chart or synthetic source-cell indices. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem exists_sharedWindowSingleMoveGeometry
    (period gridMesh minimum bound gap depth mesh height : ℕ)
    (hPeriod : 0 < period) (hMinimum : 0 < minimum)
    (hGridSize : twoWindowGridPhaseWidth period bound depth ≤ gridMesh)
    (hMesh : mesh ≤ gridMesh) (hHeight : mesh ≤ height) (time : ℤ)
    (B : HalfOpenLatticeBox 2) (input output : HalfOpenLatticeBox 3) (residue : Site 2)
    (hSpan : ∀ j, (gridMesh : ℤ) ≤ B.upper j - B.lower j)
    (hSep : input.SeparatedBy output (gap : ℤ))
    (hNormal : ∀ b : Bool, let H := if b then output else input
      time ≤ H.lower 0 ∧ H.lower 0 ≤ H.upper 0 ∧ H.upper 0 ≤ time + (height : ℤ))
    (hWidth : ∀ b : Bool, let H := if b then output else input
      ∀ j, (minimum : ℤ) ≤ H.upper j - H.lower j ∧ H.upper j - H.lower j ≤ (bound : ℤ))
    (hContact : ∀ b : Bool, let H := if b then output else input
      (H.lower 0 = time ∨ (gap : ℤ) ≤ H.lower 0 - time) ∧
      (H.upper 0 = time + (height : ℤ) ∨ (gap : ℤ) ≤ time + (height : ℤ) - H.upper 0))
    (hWalls : ∀ b : Bool, let H := if b then output else input
      ∀ j : Fin 2, B.lower j + (depth : ℤ) ≤ H.lower j.succ ∧
        H.upper j.succ + (depth : ℤ) ≤ B.upper j) :
    ∃ phase : Site 2, (∀ j, 0 ≤ phase j ∧ phase j < (gridMesh : ℤ) ∧
      phase j ≡ residue j [ZMOD (period : ℤ)]) ∧
    let lateral := fun j => wallTrimmedGridCuts (B.lower j) (B.upper j) (phase j) gridMesh
    ∀ {ι : Type} (I : Finset ι) (rib : ι → HalfOpenLatticeBox 2) (active : Prop),
    (∀ p ∈ I, ∀ j, (rib p).lower j ∈ lateral j ∧ (rib p).upper j ∈ lateral j) →
    let region := cohortCommonExterior (tailPrismBox time height B) I (fun p => tailPrismBox time height (rib p))
    RegionPathConnected WireGridAdjacent (region : Set (Site 3)) → region.Nonempty →
    (∀ b : Bool, active → let H := if b then output else input
      Fin.cons time (tailLatticeBox H).lower ∈ region) →
    Nonempty (SingleMoveBlockGeometry minimum bound gap depth mesh time height region input output active) := by
  let H (b : Bool) := if b then output else input
  let window (b : Bool) := tailLatticeBox (H b)
  obtain ⟨phase, hPhase, hWallGrid, hGaps, hAvoid⟩ :=
    exists_sharedWindowPlaneGrid period gridMesh bound depth hPeriod hGridSize B window residue hSpan
      (fun b j => (hWidth b j.succ).2) hWalls
  refine ⟨phase, hPhase, ?_⟩
  intro lateral ι I rib active hCuts region hConnected hNE hSeed
  apply singleMoveBlockGeometry_from_connectedPlaneGrid minimum bound gap depth mesh height hMinimum hHeight time
    B I rib lateral hWallGrid hCuts
    (fun j x y hx hy hxy => (Int.ofNat_le.mpr hMesh).trans (hGaps j x y hx hy hxy))
    input output active hSep hConnected hNE
  intro b ha
  exact ⟨hNormal b, hWidth b, hContact b, hSeed b ha, hAvoid b⟩

end ContinuousRectangleTilings
