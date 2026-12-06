import Theorems.RectangleTilingsAlignedNativeLandingEnclosure

/-! Exact landing and delivery facts after the native enclosure is chosen. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The free collar of each literal upright delivery avoids its own
track by height and avoids all other tracks by the two private labels.
It also avoids the entire original F/G obstacle. -/
theorem nativeDeliveryCollars_clear_of_private_labels
    {I J : Type} [Fintype I] [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ}
    (R F : HalfOpenLatticeBox 3) (mode : OpenCornerExteriorMode) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (hT : 0 < T) (hL : ∀ j, f j ≤ L j) (hAxis : ∀ t, axis t ≠ 2)
    (hTurn : ∀ t, (openCornerReach f L (openCornerTurnAxis (axis t)) : ℤ) ≤ cut t)
    (hSize : ∀ j, F.upper j - F.lower j = (f j : ℤ))
    (hBanned : ∀ j, blockedCohortMeshLabels (Finset.univ : Finset Unit) (fun _ => F) T j ⊆ banned j)
    (hSafe : ∀ t j, j ≠ (2 : Fin 3) → (X t).far j ∉ banned j)
    (hPrivate : ∀ j ≠ (2 : Fin 3), Function.Injective fun t => (X t).far j) :
    let N := (mode.nativeObstacle (openCornerAnchor F s) s f L : Set (Site 3)) ∪
      {x | ∃ t, x ∈ (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))}
    ∀ t, Disjoint (nativeDeliveryCollar R T (X t).far (s 2)).cells N := by
  intro N t
  apply Set.disjoint_left.mpr
  rintro x hCollar (hOld | ⟨u, hTrack⟩)
  · exact Set.disjoint_left.mp ((X t).deliveryCollar_disjoint_nativeObstacle R mode (s 2) hL (hTurn t)) hCollar hOld
  · by_cases he : t = u
    · subst u
      have hTrackZ := (X t).native.track_in_farRoom_height (X t).far (openCornerTurnAxis (axis t)) (hAxis t).symm
        (openCornerTurnAxis_ne_vertical _).symm ((X t).same 2 (openCornerTurnAxis_ne_vertical _).symm) hTrack
      have hCollarZ := hCollar 2
      cases hs : s 2 <;>
        simp [nativeDeliveryCollar, nativeDeliveryEnd, HalfOpenLatticeBox.axisSlab, hs] at hCollarZ <;> omega
    · let k := openCornerTurnAxis (axis u)
      have hNative : ∀ y ∈ (X u).native.outerLink.finsetCells,
          y k / gridPitch T ∈ banned k := by
        intro y hy
        apply hBanned
        apply mem_blockedCohortMeshLabels_of_interval (B := fun _ : Unit => F) (t := ()) (Finset.mem_univ _)
        exact (X u).native.native_tangent_interval _ (openCornerTurnAxis_ne _) (hSize _) hy
      apply (X u).foreignColumn_avoids_track hT (hAxis u) (X t).far hNative
        (hSafe t _ (openCornerTurnAxis_ne_vertical _)) (fun h => he (hPrivate _ (hAxis u) h)) x hTrack
      intro j hj
      apply gridRoom_interval_ediv T hT (X t).far j
      simpa only [nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hCollar j

/-- A fine-grid delivery plane beyond the actual old hull keeps the
already constructed terminal rooms on the old side and yields the
required full literal normal spans. -/
theorem nativeBeforeLanding_deliveries_of_paddedReach
    {I J : Type} [Fintype I] [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ}
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool)
    (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (lo hi : Site 3) (z : ℤ) (hT : 0 < T) (hFat : 0 < turnMargin)
    (hAxis : ∀ t, axis t ≠ 2) (hL : ∀ j, f j ≤ L j)
    (hSpan : ∀ t, 0 < (X t).native.span) (hCut : ∀ t, 0 ≤ cut t)
    (hTurnFit : ∀ t, let j := openCornerTurnAxis (axis t)
      cut t + (X t).turn + 3 * (T : ℤ) ≤ (openCornerReach f L j : ℤ) + extra)
    (hLo : ∀ j, lo j ≤ 0)
    (hHi : ∀ j, j ≠ (2 : Fin 3) → (openCornerPaddedReach f L extra j : ℤ) ≤ hi j)
    (hRoom : (openCornerPaddedReach f L extra 2 : ℤ) + (T : ℤ) + 1 ≤ z) :
    let a := openCornerAnchor F s
    let R := openCornerBox a s lo hi
    let p := physicalChartCut a s 2 z
    let before := nativeBeforeLanding R (s 2) p
    (∀ t, (placedGridRoom T (X t).far).IsNestedIn before) ∧
    ∀ t, (T : ℤ) ≤ (nativeDeliveryEnd before T (X t).far (s 2)).2 -
      (nativeDeliveryEnd before T (X t).far (s 2)).1 := by
  intro a R p before
  let H := openCornerHull a s (openCornerPaddedReach f L extra)
  have hOld := nativeBentChartBoxes_nested_paddedHull banned mode F f L s axis cut X hT hFat hAxis hL hSpan hCut hTurnFit
  have each (t : I) : (placedGridRoom T (X t).far).IsNestedIn H := hOld (.inr (t, 3))
  have hHull : H.IsNestedIn before := by
    intro j
    have hl := hLo j
    have hr := Int.natCast_nonneg (openCornerPaddedReach f L extra j)
    by_cases hj : j = 2
    · subst j
      cases hs : s 2 <;> simp [H, before, R, p, nativeBeforeLanding, openCornerHull,
        HalfOpenLatticeBox.axisSlab, openCornerBox, physicalChartCut, hs] <;> omega
    · have hh := hHi j hj
      cases hs : s j <;> simp [H, before, R, nativeBeforeLanding, openCornerHull,
        HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, openCornerBox, hs] <;> omega
  refine ⟨fun t j => ⟨(hHull j).1.trans (each t j).1, (each t j).2.1,
    (each t j).2.2.trans (hHull j).2.2⟩, ?_⟩
  intro t
  have h := each t 2
  cases hs : s 2 <;> simp [H, before, p, nativeBeforeLanding, openCornerHull, openCornerBox,
    nativeDeliveryEnd, HalfOpenLatticeBox.axisSlab, physicalChartCut, hs] at h ⊢ <;> omega

end ContinuousRectangleTilings
