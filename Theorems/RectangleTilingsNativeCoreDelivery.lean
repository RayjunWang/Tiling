import Theorems.RectangleTilingsNativeTrackGridChart
import Theorems.RectangleTilingsNetworkExteriorDetours
import Theorems.RectangleTilingsNetworkPrefixPositivePieces

/-! Literal upright core deliveries attached to the selected far rooms. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

def nativeDeliveryEnd (A : HalfOpenLatticeBox 3) (T : ℕ) (p : Site 3) (reflected : Bool) : ℤ × ℤ :=
  if reflected then (A.lower 2, (placedGridRoom T p).lower 2)
  else ((placedGridRoom T p).upper 2, A.upper 2)

def nativeDeliveryColumn (A : HalfOpenLatticeBox 3) (T : ℕ) (p : Site 3) (reflected : Bool) :
    HalfOpenLatticeBox 3 :=
  (placedGridCore T p).axisSlab 2 (nativeDeliveryEnd A T p reflected).1 (nativeDeliveryEnd A T p reflected).2

def nativeDeliveryCollar (A : HalfOpenLatticeBox 3) (T : ℕ) (p : Site 3) (reflected : Bool) :
    HalfOpenLatticeBox 3 :=
  (placedGridRoom T p).axisSlab 2 (nativeDeliveryEnd A T p reflected).1 (nativeDeliveryEnd A T p reflected).2

theorem nativeDeliveryColumn_tangent_width (A : HalfOpenLatticeBox 3) (T : ℕ) (p : Site 3)
    (reflected : Bool) (j : Fin 3) (hj : j ≠ 2) :
    (nativeDeliveryColumn A T p reflected).upper j - (nativeDeliveryColumn A T p reflected).lower j = T := by
  simp [nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridCore]
  omega

theorem nativeDeliveryColumn_joins_farRoom
    (A : HalfOpenLatticeBox 3) (T : ℕ) (p : Site 3) (reflected : Bool) :
    FatRectangularFaceAdjacent (T : ℤ) (placedGridRoom T p) (nativeDeliveryColumn A T p reflected) := by
  refine ⟨2, ?_, ?_⟩
  · cases reflected <;> simp [nativeDeliveryColumn, nativeDeliveryEnd, HalfOpenLatticeBox.axisSlab]
  · intro j hj
    have hT : (0 : ℤ) ≤ T := Int.natCast_nonneg _
    simp only [nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj,
      placedGridCore, placedGridRoom]
    rw [min_eq_right (by omega), max_eq_right (by omega)]
    omega

private theorem nativeDelivery_shell (A : HalfOpenLatticeBox 3) (T : ℕ) (p : Site 3) (reflected : Bool)
    (hDepth : (T : ℤ) ≤ (nativeDeliveryEnd A T p reflected).2 - (nativeDeliveryEnd A T p reflected).1) :
    StraightCorridorShell (nativeDeliveryCollar A T p reflected) (nativeDeliveryColumn A T p reflected)
      2 (T : ℤ) := by
  refine ⟨rfl, rfl, hDepth, ?_⟩
  intro j hj c
  have h := room_margins T p j c
  cases c with
  | none => simpa [nativeDeliveryCollar, nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab,
      Function.update_of_ne hj, annularGridInterval] using h
  | some b => cases b <;> simpa [nativeDeliveryCollar, nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab,
      Function.update_of_ne hj, annularGridInterval] using h

theorem nativeDeliveryCollar_nested (A : HalfOpenLatticeBox 3) (T : ℕ) (p : Site 3) (reflected : Bool)
    (hRoom : (placedGridRoom T p).IsNestedIn A) :
    (nativeDeliveryCollar A T p reflected).IsNestedIn A := by
  intro j
  have h := hRoom j
  by_cases hj : j = 2
  · subst j
    cases reflected <;>
      simp [nativeDeliveryCollar, nativeDeliveryEnd, HalfOpenLatticeBox.axisSlab] <;> omega
  · simpa [nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using h

theorem nativeDeliveryCollar_index {A : HalfOpenLatticeBox 3} {T : ℕ} (hT : 0 < T)
    {p : Site 3} {reflected : Bool} {x : Site 3}
    (hx : x ∈ (nativeDeliveryCollar A T p reflected).cells) :
    ∀ j ≠ (2 : Fin 3), x j / gridPitch T = p j := by
  intro j hj
  apply gridRoom_interval_ediv T hT p j (x j)
  simpa [nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hx j

/-- Removing upright core continuations preserves the connected native
exterior. The lower (respectively upper) end of each delivery lies in
its actual removed far room, and its other end is outside the chart
across the original far plane. Both lateral widths stay on the native mesh. -/
theorem nativeDeliveryColumns_exterior_connected {I : Type*}
    (S : Finset I) (A : HalfOpenLatticeBox 3) (T : ℕ) (reflected : Bool) (p : I → Site 3)
    (node : Set (Site 3)) (track : I → Set (Site 3))
    (hT : 0 < T)
    (hInitial : RegionPathConnected WireGridAdjacent
      (A.cells \ (node ∪ {x | ∃ t ∈ S, x ∈ track t})))
    (hRoom : ∀ t ∈ S, (placedGridRoom T (p t)).IsNestedIn A)
    (hDepth : ∀ t ∈ S, (T : ℤ) ≤ (nativeDeliveryEnd A T (p t) reflected).2 -
      (nativeDeliveryEnd A T (p t) reflected).1)
    (hOwnRoom : ∀ t ∈ S, (placedGridRoom T (p t)).cells ⊆ track t)
    (hOwnBand : ∀ t ∈ S, ∀ x ∈ track t,
      (placedGridRoom T (p t)).lower 2 ≤ x 2 ∧ x 2 < (placedGridRoom T (p t)).upper 2)
    (hNodeClear : ∀ t ∈ S, Disjoint (nativeDeliveryCollar A T (p t) reflected).cells node)
    (hTrackClear : ∀ t ∈ S, ∀ u ∈ S, t ≠ u → ∀ x ∈ track u,
      ¬ (∀ j ≠ (2 : Fin 3), x j / gridPitch T = p t j))
    (hPrivate : (S : Set I).Pairwise fun t u => ∃ j ≠ (2 : Fin 3), p t j ≠ p u j) :
    RegionPathConnected WireGridAdjacent
      (A.cells \ (node ∪ {x | ∃ t ∈ S, x ∈ track t ∨ x ∈ (nativeDeliveryColumn A T (p t) reflected).cells})) := by
  let R (t : I) := placedGridRoom T (p t)
  let B (t : I) := nativeDeliveryCollar A T (p t) reflected
  let C (t : I) := nativeDeliveryColumn A T (p t) reflected
  let U := A.cells \ (node ∪ {x | ∃ t ∈ S, x ∈ track t})
  have hPos : (0 : ℤ) < T := Int.natCast_pos.mpr hT
  have hShell (t : I) (ht : t ∈ S) : StraightCorridorShell (B t) (C t) 2 T :=
    nativeDelivery_shell A T (p t) reflected (hDepth t ht)
  have hSafe (t : I) (ht : t ∈ S) : (B t).cells \ (C t).cells ⊆ U := by
    intro x hx
    have hxB := hx.1
    have hNest := nativeDeliveryCollar_nested A T (p t) reflected (hRoom t ht)
    have hxA : x ∈ A.cells := fun j => ⟨(hNest j).1.trans (hxB j).1, (hxB j).2.trans_le (hNest j).2.2⟩
    refine ⟨hxA, ?_⟩
    intro ho
    have hLabel := nativeDeliveryCollar_index hT hxB
    rcases ho with hN | ⟨u, hu, hU⟩
    · exact Set.disjoint_left.mp (hNodeClear t ht) hxB hN
    · by_cases he : t = u
      · subst u
        have hb := hOwnBand t ht x hU
        have hx₂ := hxB 2
        change (B t).lower 2 ≤ x 2 ∧ x 2 < (B t).upper 2 at hx₂
        cases reflected <;>
          simp [B, nativeDeliveryCollar, nativeDeliveryEnd, HalfOpenLatticeBox.axisSlab] at hx₂ <;> omega
      · exact hTrackClear t ht u hu he x hU hLabel
  have hEnd (t : I) (ht : t ∈ S) : Disjoint U (StraightCorridorShell.endSites (B t) (C t) 2) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hXZ := hx.1 2
    have hY : x 2 = (B t).lower 2 - 1 ∨ x 2 = (B t).upper 2 := hy.1
    have hCross : ∀ j ≠ (2 : Fin 3), (R t).lower j ≤ x j ∧ x j < (R t).upper j := by
      intro j hj
      have h := hy.2 j hj
      simp only [C, nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab,
        Function.update_of_ne hj, placedGridCore] at h
      simp only [R, placedGridRoom]
      omega
    have hZ : (R t).lower 2 ≤ x 2 ∧ x 2 < (R t).upper 2 := by
      have hr : (placedGridRoom T (p t)).upper 2 - (placedGridRoom T (p t)).lower 2 =
          3 * (T : ℤ) := by simp [placedGridRoom]
      cases reflected <;>
        simp only [B, nativeDeliveryCollar, nativeDeliveryEnd, Bool.false_eq_true, if_false, if_true,
          HalfOpenLatticeBox.axisSlab, Function.update_self, R] at hY ⊢ <;> omega
    have hInRoom : x ∈ (R t).cells := by
      intro j
      by_cases hj : j = 2
      · subst j
        exact hZ
      · exact hCross j hj
    exact hx.2 (Or.inr ⟨t, ht, hOwnRoom t ht hInRoom⟩)
  have hSep (t : I) (ht : t ∈ S) (u : I) (hu : u ∈ S) (hne : t ≠ u) :
      Disjoint ((B t).cells \ (C t).cells) (C u).cells := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨j, hj, hDiff⟩ := hPrivate ht hu hne
    have hyB : x ∈ (B u).cells := fun j =>
      ⟨((hShell u hu).nested hPos.le j).1.trans (hy j).1,
        (hy j).2.trans_le ((hShell u hu).nested hPos.le j).2.2⟩
    exact hDiff ((nativeDeliveryCollar_index hT hx.1 j hj).symm.trans
      (nativeDeliveryCollar_index hT hyB j hj))
  have hConn := StraightCorridorShell.ambient_sdiff_finite_cores_connected S B C (fun _ => 2)
    (fun _ => (T : ℤ)) hShell (fun _ _ => hPos) hInitial hSafe hEnd hSep
  convert hConn using 1
  ext x
  simp only [C, Set.mem_diff, Set.mem_union, Set.mem_setOf_eq]
  aesop

/-- The delivered rectangle tiles below the literal event even when
the physical event height is unrelated to the common period. -/
theorem TwoAxisCondition.exists_positiveNativeDeliveryPrefix_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
      (i : Fin 4) (A : HalfOpenLatticeBox 3) (T : ℕ) (p : Site 3)
      (reflected : Bool) (start : ℤ) (front : ℕ),
      M ∣ T → D ≤ front →
      (D : ℤ) ≤ (nativeDeliveryEnd A T p reflected).2 - (nativeDeliveryEnd A T p reflected).1 →
      FiniteRegionTiling P (extrudedRegion i start front (nativeDeliveryColumn A T p reflected).finsetCells) := by
  obtain ⟨D, hD, fill⟩ := hP.exists_networkPrefixPrism_threshold_four
  refine ⟨D, hD, fun M hM i A T p reflected start front hMT hFront hDepth => ?_⟩
  apply fill M hM i 2 _ start front hFront hDepth
  · intro j
    by_cases hj : j = 2
    · subst j
      have hD' : (0 : ℤ) ≤ (D : ℤ) := Int.natCast_nonneg _
      change (nativeDeliveryEnd A T p reflected).1 ≤ (nativeDeliveryEnd A T p reflected).2
      omega
    · exact sub_nonneg.mp (by rw [nativeDeliveryColumn_tangent_width A T p reflected j hj]; positivity)
  · intro j hj
    rw [nativeDeliveryColumn_tangent_width A T p reflected j hj]
    exact Int.natCast_dvd_natCast.mpr hMT

theorem StackedPhysicalExit.track_in_farRoom_height {T minSpan extra : ℕ}
    {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3}
    (E : StackedPhysicalExit T minSpan extra F f L s axis)
    (p : Site 3) (j : Fin 3) (hAxis : (2 : Fin 3) ≠ axis) (hJ : (2 : Fin 3) ≠ j)
    (hp : p 2 = E.site 2) {x : Site 3} (hx : x ∈ E.bentTrackCells p j) :
    (placedGridRoom T p).lower 2 ≤ x 2 ∧ x 2 < (placedGridRoom T p).upper 2 := by
  have hEnds := E.profile.transverse 2 hAxis
  change (placedGridRoom T E.site).lower 2 = E.outerLink.lower 2 ∧
    (placedGridRoom T E.site).upper 2 = E.outerLink.upper 2 ∧ _ at hEnds
  have hR : (placedGridRoom T p).lower 2 = (placedGridRoom T E.site).lower 2 ∧
      (placedGridRoom T p).upper 2 = (placedGridRoom T E.site).upper 2 := by simp [placedGridRoom, hp]
  simp only [StackedPhysicalExit.bentTrackCells, Finset.mem_union] at hx
  rcases hx with ((hx | hx) | hx) | hx
  · simpa only [hR.1, hR.2, hEnds.1, hEnds.2.1] using (E.outerLink.mem_finsetCells_iff x).mp hx 2
  · simpa only [hR.1, hR.2] using ((placedGridRoom T E.site).mem_finsetCells_iff x).mp hx 2
  · have hh := ((placedGridBend T E.site p j (s j) false).mem_finsetCells_iff x).mp hx 2
    simpa [placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hJ, hR.1, hR.2] using hh
  · exact ((placedGridRoom T p).mem_finsetCells_iff x).mp hx 2

theorem FixedApertureBentExit.deliveryCollar_disjoint_nativeObstacle
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (A : HalfOpenLatticeBox 3) (mode : OpenCornerExteriorMode) (reflected : Bool)
    (hL : ∀ j, f j ≤ L j) (hTurn : (openCornerReach f L (openCornerTurnAxis axis) : ℤ) ≤ cut) :
    Disjoint (nativeDeliveryCollar A T X.far reflected).cells
      (mode.nativeObstacle (openCornerAnchor F s) s f L : Set (Site 3)) := by
  apply Set.disjoint_left.mpr
  intro x hx hn
  let j := openCornerTurnAxis axis
  let a := openCornerAnchor F s
  have hj : j ≠ 2 := openCornerTurnAxis_ne_vertical _
  have hBox : (placedGridRoom T X.far).lower j ≤ x j ∧ x j < (placedGridRoom T X.far).upper j := by
    simpa [nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hx j
  obtain ⟨_, hF, hG⟩ := openCornerArenas_hull_cover a s f L hL
  have hN := mode.nativeObstacle_subset_full a s f L hL hn
  change x ∈ (openCornerArenas a s f L).fArena.finsetCells ∪ (openCornerArenas a s f L).gArena at hN
  have hInside : x ∈ (openCornerHull a s (openCornerReach f L)).finsetCells :=
    (Finset.mem_union.mp hN).elim (fun hp => hF hp) (fun hp => hG hp)
  rw [openCornerHull, mem_openCornerBox] at hInside
  have hNear := (hInside j).2
  have hFar := X.turn_plane
  change (if s j then (placedGridRoom T X.far).upper j = a j - cut - X.turn
    else (placedGridRoom T X.far).lower j = a j + cut + X.turn) at hFar
  have hc : (openCornerReach f L j : ℤ) ≤ cut := hTurn
  have hTurnNonneg : (0 : ℤ) ≤ X.turn := Int.natCast_nonneg _
  cases hs : s j
  · have hNear' : x j - a j < (openCornerReach f L j : ℤ) := by
      simpa only [openCornerCoordinate, hs, Bool.false_eq_true, if_false] using hNear
    simp only [hs, Bool.false_eq_true, if_false] at hFar
    omega
  · have hNear' : a j - 1 - x j < (openCornerReach f L j : ℤ) := by
      simpa only [openCornerCoordinate, hs, if_true] using hNear
    simp only [hs, if_true] at hFar
    omega

/-- Instantiate the delivery construction on the selected native bent
tracks. Its own turn is already beyond the actual native node. The
global private labels keep foreign tracks out of every lateral collar. -/
theorem nativeDeliveryColumns_from_fixedAperture {I J : Type*} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) {T pad minSpan turnMargin extra : ℕ}
    (A : HalfOpenLatticeBox 3) (mode : OpenCornerExteriorMode)
    (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool)
    (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (hT : 0 < T) (hL : ∀ j, f j ≤ L j)
    (hAxis : ∀ t, axis t ≠ 2)
    (hTurn : ∀ t, (openCornerReach f L (openCornerTurnAxis (axis t)) : ℤ) ≤ cut t)
    (hSize : ∀ j, F.upper j - F.lower j = (f j : ℤ))
    (hBanned : ∀ j, blockedCohortMeshLabels (Finset.univ : Finset Unit) (fun _ => F) T j ⊆ banned j)
    (hSafe : ∀ t j, j ≠ (2 : Fin 3) → (X t).far j ∉ banned j)
    (hPrivate : ∀ j ≠ (2 : Fin 3), Function.Injective fun t => (X t).far j)
    (hRoom : ∀ t, (placedGridRoom T (X t).far).IsNestedIn A)
    (hDepth : ∀ t, (T : ℤ) ≤ (nativeDeliveryEnd A T (X t).far (s 2)).2 -
      (nativeDeliveryEnd A T (X t).far (s 2)).1) :
    let O := (mode.nativeObstacle (openCornerAnchor F s) s f L : Set (Site 3))
    let E (t : I) := ((X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t)) : Set (Site 3))
    RegionPathConnected WireGridAdjacent (A.cells \ (O ∪ {x | ∃ t, x ∈ E t})) →
    RegionPathConnected WireGridAdjacent
      (A.cells \ (O ∪ {x | ∃ t, x ∈ E t ∨ x ∈ (nativeDeliveryColumn A T (X t).far (s 2)).cells})) := by
  classical
  intro O E hConn
  have hInit : RegionPathConnected WireGridAdjacent (A.cells \ (O ∪ {x | ∃ t ∈ (Finset.univ : Finset I), x ∈ E t})) := by
    simpa only [Finset.mem_univ, true_and] using hConn
  have hPos : (0 : ℤ) < T := Int.natCast_pos.mpr hT
  have hResult := nativeDeliveryColumns_exterior_connected Finset.univ A T (s 2) (fun t => (X t).far)
    O E hT hInit (fun t _ => hRoom t) (fun t _ => hDepth t) ?_ ?_ ?_ ?_ ?_
  · simpa only [Finset.mem_univ, true_and] using hResult
  · intro t _ x hx
    exact Finset.mem_union_right _ (((placedGridRoom T (X t).far).mem_finsetCells_iff x).mpr hx)
  · intro t _ x hx
    exact (X t).native.track_in_farRoom_height (X t).far (openCornerTurnAxis (axis t)) (hAxis t).symm
      (openCornerTurnAxis_ne_vertical _).symm ((X t).same 2 (openCornerTurnAxis_ne_vertical _).symm) hx
  · exact fun t _ => (X t).deliveryCollar_disjoint_nativeObstacle A mode (s 2) hL (hTurn t)
  · intro t _ u _ htu x hx
    apply (X u).foreignColumn_avoids_track hT (hAxis u) (X t).far ?_
      (hSafe t _ (openCornerTurnAxis_ne_vertical _))
      (fun he => htu (hPrivate _ (hAxis u) he)) x hx
    intro y hy
    apply hBanned
    apply mem_blockedCohortMeshLabels_of_interval (B := fun _ : Unit => F) (t := ())
      (Finset.mem_univ _)
    exact (X u).native.native_tangent_interval _ (openCornerTurnAxis_ne _) (hSize _) hy
  · intro t _ u _ htu
    exact ⟨0, by decide, fun he => htu (hPrivate 0 (by decide) he)⟩

end ContinuousRectangleTilings
