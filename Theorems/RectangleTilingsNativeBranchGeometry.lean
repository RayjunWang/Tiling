import Theorems.RectangleTilingsNativeRestoredPartition
import Theorems.RectangleTilingsNativeBranchOutlet

/-! Exact separation of the original native terminal from its continuation. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem OpenCornerExteriorMode.fInput_subset_nativeTerminals
    (mode : OpenCornerExteriorMode) (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    (openCornerArenas a s f L).footprint.finsetCells ⊆ mode.nativeTerminals a s f L := by
  cases mode <;> first | exact Finset.Subset.refl _ | exact Finset.subset_union_left

theorem OpenCornerExteriorMode.gInput_subset_nativeTerminals
    (mode : OpenCornerExteriorMode) (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hMode : mode.hasExit 1) :
    (openCornerArenas a s f L).gTerminal ⊆ mode.nativeTerminals a s f L := by
  cases mode
  · simp [OpenCornerExteriorMode.hasExit] at hMode
  · simp [OpenCornerExteriorMode.hasExit] at hMode
  · exact Finset.subset_union_right
  · exact Finset.subset_union_right

/-- Every continuation uses its literal arm/core, horizontal track,
upright column and landing. None overlaps either literal terminal
present in the mode. The physical stage clearance is the same as
the clearance already used for the exterior construction. -/
theorem nativePathCore_disjoint_nativeTerminals {I J : Type} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) {T pad minSpan turnMargin extra : ℕ}
    (mode : OpenCornerExteriorMode) (F R : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (wing : ℕ) (plane : ℤ) (fat : ℕ)
    (hTpos : 0 < T) (hT : fat ≤ T) (hPad : fat ≤ pad)
    (hF : fat ≤ f 1) (hFL : f 0 + fat ≤ L 0) (hL : ∀ j, f j ≤ L j)
    (hTag : ∀ j, mode.hasExit j ↔ ∃ t, axis t = j) :
    let a := openCornerAnchor F s
    let before := nativeBeforeLanding R (s 2) plane
    (∀ t, Disjoint (nativeDeliveryCollar before T (X t).far (s 2)).cells
      (mode.nativeObstacle a s f L : Set (Site 3))) →
    (∀ x ∈ mode.nativeObstacle a s f L, if s 2 then plane ≤ x 2 else x 2 < plane) →
    ∀ t, Disjoint (mode.nativeTerminals a s f L) ((X t).nativePathCore R wing plane) := by
  intro a before hSafe hPlane t
  let B := (X t).native
  let Q := B.bentTrackCells (X t).far (openCornerTurnAxis (axis t))
  let U := nativeDeliveryColumn before T (X t).far (s 2)
  let V := nativeLandingRoom R T wing (X t).far (s 2) plane
  have hActive : axis t ≠ 2 :=
    OpenCornerExteriorMode.hasExit_ne_vertical ((hTag _).mpr ⟨t, rfl⟩)
  have hSource : mode.nativeTerminals a s f L ⊆ mode.nativeObstacle a s f L := by
    rw [mode.nativeObstacle_eq_terminals_union_arms a s f L hL axis hTag]
    exact Finset.subset_union_left
  have hArm : Disjoint B.literalArmCore.finsetCells (mode.nativeTerminals a s f L) :=
    (nativeExitArm_disjoint_terminals mode a s f L hL (axis t) hActive).mono_left
      (((X t).literalArmShell fat hActive hT hPad hF hFL).nested (Int.natCast_nonneg fat)).finsetCells_subset
  have hTrack : Disjoint (Q : Set (Site 3)) (mode.nativeObstacle a s f L : Set (Site 3)) := by
    obtain ⟨E, _, hFace, _, _, hNest, _, _, _⟩ :=
      B.exists_bentTrack_detourEnvelope (X t).far (openCornerTurnAxis (axis t))
        (openCornerTurnAxis_ne_vertical _).symm hActive.symm (openCornerTurnAxis_ne _)
        (X t).same hTpos
    exact (bentTrackEnvelope_disjoint_native mode a s f L hL (axis t) E hFace).mono_left hNest
  have hU : (U.finsetCells : Set (Site 3)) ⊆ (nativeDeliveryCollar before T (X t).far (s 2)).cells := by
    intro x hx j
    have hh := (U.mem_finsetCells_iff x).mp hx j
    by_cases hj : j = 2
    · subst j
      simpa [U, nativeDeliveryColumn, nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab] using hh
    · have ht := Int.natCast_nonneg T
      simp only [nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridRoom]
      simp only [U, nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridCore] at hh
      omega
  apply Finset.disjoint_left.mpr
  intro x hx h
  have hn := hSource hx
  change x ∈ (B.literalArmCore.finsetCells ∪ Q) ∪ U.finsetCells ∪ V.finsetCells at h
  rcases Finset.mem_union.mp h with h | h
  · rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact Finset.disjoint_left.mp hArm h hx
      · exact Set.disjoint_left.mp hTrack h hn
    · exact Set.disjoint_left.mp (hSafe t) (hU h) hn
  · have hh := (V.mem_finsetCells_iff x).mp h 2
    have hp := hPlane x hn
    cases hs : s 2 <;> simp [V, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, hs] at hh hp <;> omega

end ContinuousRectangleTilings
