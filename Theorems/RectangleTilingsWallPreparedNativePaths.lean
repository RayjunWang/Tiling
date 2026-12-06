import Theorems.RectangleTilingsWallReserveOwnerGeometry
import Theorems.RectangleTilingsPreparedNativePaths

/-! The prepared physical paths return both periodic core and wall-eligible native certificates. -/
set_option autoImplicit false
set_option maxHeartbeats 5800000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem exists_wallPreparedNativePathCertificates {I J : Type} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) {T pad minSpan turnMargin extra : ℕ}
    (mode : OpenCornerExteriorMode) (ambient F R : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (M fat pathWidth wing reserve : ℕ) (plane : ℤ)
    (hMT : M ∣ T) (hMW : M ∣ wing)
    (hT : max fat pathWidth ≤ T) (hPad : max fat pathWidth ≤ pad)
    (hf : ∀ j, max fat pathWidth ≤ f j) (hFL : ∀ j, f j + max fat pathWidth ≤ L j)
    (hTurn : max fat pathWidth ≤ turnMargin) (hSpan : ∀ t, max fat pathWidth ≤ (X t).native.span)
    (hTag : ∀ j, mode.hasExit j ↔ ∃ t, axis t = j)
    (hReserve : reserve < fat) (hTurnCut : ∀ t, (reserve : ℤ) < cut t) :
    let a := openCornerAnchor F s
    let A := openCornerArenas a s f L
    let old := (mode.nativeObstacle a s f L : Set (Site 3)) ∪
      {x | ∃ t, x ∈ (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))}
    let before := nativeBeforeLanding R (s 2) plane
    let path (t : I) := (X t).nativePathCore R wing plane
    let land (t : I) := nativeLandingRoom R T wing (X t).far (s 2) plane
    (∀ j, if s j then a j = ambient.upper j ∨ a j < ambient.upper j - (reserve : ℤ)
      else a j = ambient.lower j ∨ ambient.lower j + (reserve : ℤ) < a j) →
    (∀ j, if s j then ambient.lower j + (reserve : ℤ) < R.lower j else R.upper j < ambient.upper j - (reserve : ℤ)) →
    (∀ t j, j ≠ (2 : Fin 3) → ambient.lower j + (reserve : ℤ) < (land t).lower j ∧
      (land t).upper j < ambient.upper j - (reserve : ℤ)) →
    (∀ v, (A.terminalBoxes v).IsNestedIn R) → (∀ t, path t ⊆ R.finsetCells) →
    (∀ x ∈ old, if s 2 then plane ≤ x 2 else x 2 < plane) →
    (∀ t, Disjoint (nativeDeliveryCollar before T (X t).far (s 2)).cells old) →
    (∀ t, ((max fat pathWidth : ℕ) : ℤ) ≤ (nativeDeliveryEnd before T (X t).far (s 2)).2 -
      (nativeDeliveryEnd before T (X t).far (s 2)).1) →
    (if s 2 then ((max fat pathWidth : ℕ) : ℤ) ≤ plane - R.lower 2 else
      ((max fat pathWidth : ℕ) : ℤ) ≤ R.upper 2 - plane) →
    (∀ t, Nonempty (CohortCoreCover M pathWidth (path t)) ∧
      (∃ N : NativeAuxiliaryBranch fat (if axis t = 0 then A.footprint.finsetCells else A.gTerminal) (path t) (land t),
        (∀ p, EarlyWallReserve.EligibleBox ambient (N.chart.cell p) reserve) ∧
        ∀ p, EarlyWallReserve.EligibleBox ambient (N.inputChart.box p) reserve) ∧
      (axis t = 1 → ∀ w u : Fin 2 → ℕ, f 1 + w 0 + fat ≤ L 1 → f 2 + w 1 + fat ≤ L 2 →
        let C : StartingColumnCollar := ⟨a, s, f, L, w, u⟩
        ∃ N : NativeAuxiliaryBranch fat C.remainingG (path t) (land t),
          (∀ p, EarlyWallReserve.EligibleBox ambient (N.chart.cell p) reserve) ∧
          ∀ p, EarlyWallReserve.EligibleBox ambient (N.inputChart.box p) reserve)) := by
  intro a A old before path land hNear hFar hTang hTerms hPath hOld hSafe hDepth hLand t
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
  exact (X t).exists_wallEligibleNativeAuxiliaryBranch ambient R wing plane fat reserve hAxis
    (hf'.trans hT) (hf'.trans hPad) (fun j => hf'.trans (hf j)) (hThin _ hf') (hf'.trans (hSpan t)) (hf'.trans hTurn)
    hReserve (hTurnCut t) hNear hFar (hTang t) hTerms (hPath t)
    ((Int.ofNat_le.mpr hf').trans (hDepth t)) (hVert _ hf') hInside hClear

end ContinuousRectangleTilings
