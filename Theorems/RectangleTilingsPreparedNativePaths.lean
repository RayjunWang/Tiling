import Theorems.RectangleTilingsNativeAuxiliaryBranches
import Theorems.RectangleTilingsNativeBranchFamily
import Theorems.RectangleTilingsWideLandingChartWindows

/-! Read both positive path certificates directly from the prepared native geometry. -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The actual entry cores lie in the same old obstacle-and-track set
whose clear delivery collar was used for the projected exterior. -/
theorem nativePath_enter_subset_old {I J : Type} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) {T pad minSpan turnMargin extra : ℕ}
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (fat : ℕ) (hT : fat ≤ T) (hPad : fat ≤ pad) (hf : fat ≤ f 1) (hFL : f 0 + fat ≤ L 0)
    (hL : ∀ j, f j ≤ L j) (hTag : ∀ j, mode.hasExit j ↔ ∃ t, axis t = j) :
    let a := openCornerAnchor F s
    let old := (mode.nativeObstacle a s f L : Set (Site 3)) ∪
      {x | ∃ t, x ∈ (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))}
    ∀ t, (↑((X t).native.literalArmCore.finsetCells ∪
      (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))) : Set (Site 3)) ⊆ old := by
  intro a old t x hx
  rcases Finset.mem_union.mp hx with h | h
  · left
    have ht : axis t ≠ 2 := OpenCornerExteriorMode.hasExit_ne_vertical ((hTag _).mpr ⟨t, rfl⟩)
    have hs := (((X t).literalArmShell fat ht hT hPad hf hFL).nested
      (Int.natCast_nonneg fat)).finsetCells_subset h
    change x ∈ mode.nativeObstacle a s f L
    rw [mode.nativeObstacle_eq_terminals_union_arms a s f L hL axis hTag]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hs⟩)
  · exact Or.inr ⟨t, h⟩

/-- Both the two-periodic lower arms and the finitely marked upper paths
are certificates of the identical physical core. Starting branches can
use the original G input or the actual selected trimmed G pieces. -/
theorem exists_preparedNativePathCertificates {I J : Type} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) {T pad minSpan turnMargin extra : ℕ}
    (mode : OpenCornerExteriorMode) (F R : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (M fat pathWidth wing : ℕ) (plane : ℤ)
    (hMT : M ∣ T) (hMW : M ∣ wing)
    (hT : max fat pathWidth ≤ T) (hPad : max fat pathWidth ≤ pad)
    (hf : ∀ j, max fat pathWidth ≤ f j) (hFL : ∀ j, f j + max fat pathWidth ≤ L j)
    (hTurn : max fat pathWidth ≤ turnMargin) (hSpan : ∀ t, max fat pathWidth ≤ (X t).native.span)
    (hTag : ∀ j, mode.hasExit j ↔ ∃ t, axis t = j) :
    let a := openCornerAnchor F s
    let A := openCornerArenas a s f L
    let old := (mode.nativeObstacle a s f L : Set (Site 3)) ∪
      {x | ∃ t, x ∈ (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))}
    let before := nativeBeforeLanding R (s 2) plane
    let path (t : I) := (X t).nativePathCore R wing plane
    let land (t : I) := nativeLandingRoom R T wing (X t).far (s 2) plane
    (∀ x ∈ old, if s 2 then plane ≤ x 2 else x 2 < plane) →
    (∀ t, Disjoint (nativeDeliveryCollar before T (X t).far (s 2)).cells old) →
    (∀ t, ((max fat pathWidth : ℕ) : ℤ) ≤ (nativeDeliveryEnd before T (X t).far (s 2)).2 -
      (nativeDeliveryEnd before T (X t).far (s 2)).1) →
    (if s 2 then ((max fat pathWidth : ℕ) : ℤ) ≤ plane - R.lower 2 else
      ((max fat pathWidth : ℕ) : ℤ) ≤ R.upper 2 - plane) →
    (∀ t, Nonempty (CohortCoreCover M pathWidth (path t)) ∧
      Nonempty (NativeAuxiliaryBranch fat (if axis t = 0 then A.footprint.finsetCells else A.gTerminal) (path t) (land t)) ∧
      (axis t = 1 → ∀ w u : Fin 2 → ℕ, f 1 + w 0 + fat ≤ L 1 → f 2 + w 1 + fat ≤ L 2 →
        let C : StartingColumnCollar := ⟨a, s, f, L, w, u⟩
        Nonempty (NativeAuxiliaryBranch fat C.remainingG (path t) (land t)))) := by
  intro a A old before path land hOld hSafe hDepth hLand t
  let width := max fat pathWidth
  have hL (j : Fin 3) : f j ≤ L j := (Nat.le_add_right _ _).trans (hFL j)
  have hThin (k : ℕ) (hk : k ≤ width) : ∀ j, f j + k ≤ L j :=
    fun j => (Nat.add_le_add_left hk _).trans (hFL j)
  have hEnter := nativePath_enter_subset_old banned mode F f L s axis cut X width hT hPad (hf 1)
    (hFL 0) hL hTag t
  have hAxis : axis t ≠ 2 := OpenCornerExteriorMode.hasExit_ne_vertical ((hTag _).mpr ⟨t, rfl⟩)
  let enter := (X t).native.literalArmCore.finsetCells ∪ (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))
  have hInside (x : Site 3) (hx : x ∈ enter) : if s 2 then plane ≤ x 2 else x 2 < plane := hOld x (hEnter hx)
  have hClear : Disjoint enter (nativeDeliveryCollar before T (X t).far (s 2)).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    exact Set.disjoint_left.mp (hSafe t) (((nativeDeliveryCollar before T (X t).far (s 2)).mem_finsetCells_iff x).mp h)
      (hEnter hx)
  have hVert (k : ℕ) (hk : k ≤ width) :
      if s 2 then (k : ℤ) ≤ plane - R.lower 2 else (k : ℤ) ≤ R.upper 2 - plane := by
    have h := Int.ofNat_le.mpr hk
    cases hs : s 2 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at hLand ⊢ <;> exact h.trans hLand
  have hp := le_max_right fat pathWidth
  have hf' := le_max_left fat pathWidth
  refine ⟨⟨(X t).nativePathCoreCover R wing plane M pathWidth hAxis (hp.trans hT) (hp.trans hPad)
    (hp.trans (hf 1)) (hThin _ hp 0) (hp.trans (hSpan t)) (hp.trans hTurn) hMT hMW
    ((Int.ofNat_le.mpr hp).trans (hDepth t)) (hVert _ hp) hInside hClear⟩, ?_⟩
  exact (X t).exists_nativeAuxiliaryBranch R wing plane fat hAxis (hf'.trans hT) (hf'.trans hPad)
    (fun j => hf'.trans (hf j)) (hThin _ hf') (hf'.trans (hSpan t)) (hf'.trans hTurn)
    ((Int.ofNat_le.mpr hf').trans (hDepth t)) (hVert _ hf') hInside hClear

end ContinuousRectangleTilings
