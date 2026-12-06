import Theorems.RectangleTilingsNativeCorePrefix
import Theorems.RectangleTilingsNativeLandingChart

/-! Literal complement left by the complete native path and terminals. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem nativeExitArm_disjoint_terminals (mode : OpenCornerExteriorMode)
    (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (hL : ∀ j, f j ≤ L j)
    (axis : Fin 3) (hAxis : axis ≠ 2) :
    Disjoint (nativeExitArm a s f L axis).finsetCells (mode.nativeTerminals a s f L) := by
  let A := openCornerArenas a s f L
  have p := openCornerArenas_partitions a s f L hL
  have hKind : axis = 0 ∨ axis = 1 := by fin_cases axis <;> simp_all
  have hFoot : A.footprint.finsetCells ⊆ A.fArena.finsetCells := p.fArena_split ▸ Finset.subset_union_left
  have hF : A.fArm.finsetCells ⊆ A.fArena.finsetCells := p.fArena_split ▸ Finset.subset_union_right
  have hG : A.gArm.finsetCells ⊆ A.gArena := p.gArena_split ▸ Finset.subset_union_right
  have hGT : A.gTerminal ⊆ A.gArena := p.gArena_split ▸ Finset.subset_union_left
  have hTerm : mode.nativeTerminals a s f L ⊆ A.footprint.finsetCells ∪ A.gTerminal := by
    cases mode <;> first | exact Finset.subset_union_left | exact Finset.Subset.refl _
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hY := Finset.mem_union.mp (hTerm hy)
  rcases hKind with h | h
  · rw [h, nativeExitArm_zero] at hx
    exact hY.elim (fun hy => Finset.disjoint_left.mp p.fSplit_disjoint hy hx)
      (fun hy => Finset.disjoint_left.mp p.arenas_disjoint (hF hx) (hGT hy))
  · rw [h, nativeExitArm_one] at hx
    exact hY.elim (fun hy => Finset.disjoint_left.mp p.arenas_disjoint (hFoot hy) (hG hx))
      (fun hy => Finset.disjoint_left.mp p.gSplit_disjoint hy hx)

/-- The projected region filled at the native outlet is exactly the
enclosure minus the literal terminals and the prescribed complete cores. -/
theorem nativeLanding_restored_eq_sdiff {I J : Type} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) {T pad minSpan turnMargin extra : ℕ}
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (lo hi : Site 3) (wing : ℕ) (z : ℤ) (fat : ℕ)
    (hTpos : 0 < T) (hT : fat ≤ T) (hPad : fat ≤ pad)
    (hf : fat ≤ f 1) (hfL : f 0 + fat ≤ L 0) (hL : ∀ j, f j ≤ L j)
    (hLo : ∀ j, lo j ≤ 0) (hHi : ∀ j, (openCornerReach f L j : ℤ) ≤ hi j) (hz : (f 2 : ℤ) ≤ z)
    (hAxis : Function.Injective axis) (hTag : ∀ j, mode.hasExit j ↔ ∃ t, axis t = j) :
    let a := openCornerAnchor F s
    let R := openCornerBox a s lo hi
    let p := physicalChartCut a s 2 z
    let before := nativeBeforeLanding R (s 2) p
    let arm (t : I) := (nativeExitArm a s f L (axis t)).finsetCells
    let core (t : I) := (X t).native.literalArmCore.finsetCells
    let boxes := nativeLandingChartBoxes mode F R f L s axis (fun t => (X t).native) (fun t => (X t).far) wing p
    let U := cohortCommonExterior R Finset.univ boxes
    (∀ t, Disjoint (nativeDeliveryCollar before T (X t).far (s 2)).cells
      (mode.nativeObstacle a s f L : Set (Site 3))) →
    U ∪ Finset.univ.biUnion (fun t => arm t \ core t) =
      R.finsetCells \ (mode.nativeTerminals a s f L ∪ Finset.univ.biUnion (fun t => (X t).nativePathCore R wing p)) := by
  classical
  intro a R p before arm core boxes U hSafe
  let track (t : I) := (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))
  let U2 (t : I) := (nativeDeliveryColumn before T (X t).far (s 2)).finsetCells
  let V (t : I) := (nativeLandingRoom R T wing (X t).far (s 2) p).finsetCells
  let extraCells := Finset.univ.biUnion fun t => (track t ∪ U2 t) ∪ V t
  let terminals := mode.nativeTerminals a s f L
  have hAxis' (t : I) : axis t ≠ 2 :=
    OpenCornerExteriorMode.hasExit_ne_vertical ((hTag _).mpr ⟨t, rfl⟩)
  have hMode := mode.nativeObstacle_eq_terminals_union_arms a s f L hL axis hTag
  have hIn (t : I) (x : Site 3) (hx : x ∈ arm t) : x ∈ mode.nativeObstacle a s f L := by
    rw [hMode]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hx⟩)
  have hRc (j : Fin 3) : f j ≤ openCornerReach f L j := by
    fin_cases j
    · exact hL 0
    · simp [openCornerReach]
    · exact hL 2
  have hOrient (t : I) {x : Site 3} (hx : x ∈ arm t) :
      ∀ j, 0 ≤ openCornerCoordinate a s x j ∧
        openCornerCoordinate a s x j < openCornerReach f L j := by
    change x ∈ (nativeExitArm a s f L (axis t)).finsetCells at hx
    rw [nativeExitArm, mem_openCornerBox] at hx
    intro j
    obtain ⟨hl, hu⟩ := hx j
    by_cases h : j = axis t
    · simp only [if_pos h] at hl hu
      constructor
      · by_cases h0 : axis t = 0
        · simp only [if_pos h0] at hl
          exact (Int.natCast_nonneg _).trans hl
        · simp only [if_neg h0] at hl
          exact (Int.natCast_nonneg _).trans hl
      · simpa only [← h] using hu
    · simp only [if_neg h] at hl hu
      exact ⟨hl, hu.trans_le (Int.ofNat_le.mpr (hRc j))⟩
  have hTrack (u : I) : Disjoint (track u : Set (Site 3)) (mode.nativeObstacle a s f L : Set (Site 3)) := by
    obtain ⟨B, _, hFace, _, _, hNest, _, _, _⟩ :=
      (X u).native.exists_bentTrack_detourEnvelope (X u).far (openCornerTurnAxis (axis u))
        (openCornerTurnAxis_ne_vertical _).symm (hAxis' u).symm (openCornerTurnAxis_ne _)
        (X u).same hTpos
    exact (bentTrackEnvelope_disjoint_native mode a s f L hL (axis u) B hFace).mono_left hNest
  have hU2 (u : I) : (U2 u : Set (Site 3)) ⊆ (nativeDeliveryCollar before T (X u).far (s 2)).cells := by
    intro x hx j
    have h := ((nativeDeliveryColumn before T (X u).far (s 2)).mem_finsetCells_iff x).mp hx j
    by_cases hj : j = 2
    · subst j
      simpa [nativeDeliveryColumn, nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab] using h
    · have hT' := Int.natCast_nonneg T
      simp only [nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridCore] at h
      simp only [nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridRoom]
      omega
  have hArmV (t u : I) : Disjoint (arm t) (V u) := by
    apply Finset.disjoint_left.mpr
    intro x hx hv
    have ht : openCornerCoordinate a s x 2 < f 2 := by
      change x ∈ (nativeExitArm a s f L (axis t)).finsetCells at hx
      rw [nativeExitArm, mem_openCornerBox] at hx
      simpa only [if_neg (hAxis' t).symm] using (hx 2).2
    have h := ((nativeLandingRoom R T wing (X u).far (s 2) p).mem_finsetCells_iff x).mp hv 2
    cases hs : s 2 <;>
      simp [nativeLandingRoom, HalfOpenLatticeBox.axisSlab, p, physicalChartCut, openCornerCoordinate, hs] at h ht <;>
      omega
  have hOwn (t : I) (_ht : t ∈ (Finset.univ : Finset I)) : arm t ⊆ R.finsetCells \ (terminals ∪ extraCells) := by
    intro x hx
    apply Finset.mem_sdiff.mpr
    constructor
    · rw [mem_openCornerBox]
      exact fun j => ⟨(hLo j).trans ((hOrient t hx j).1),
        ((hOrient t hx j).2).trans_le (hHi j)⟩
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · exact Finset.disjoint_left.mp (nativeExitArm_disjoint_terminals mode a s f L hL (axis t) (hAxis' t)) hx h
      · obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp h
        rcases Finset.mem_union.mp hu with hu | hu
        · rcases Finset.mem_union.mp hu with hu | hu
          · exact Set.disjoint_left.mp (hTrack u) hu (hIn t x hx)
          · exact Set.disjoint_left.mp (hSafe u) (hU2 u hu) (hIn t x hx)
        · exact Finset.disjoint_left.mp (hArmV t u) hx hu
  have hCore (t : I) (_ht : t ∈ (Finset.univ : Finset I)) : core t ⊆ arm t :=
    (((X t).literalArmShell fat (hAxis' t) hT hPad hf hfL).nested
      (Int.natCast_nonneg fat)).finsetCells_subset
  have hPair : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint arm :=
    fun t _ u _ htu => nativeExitArms_disjoint a s f L hL (hAxis' t) (hAxis' u) (hAxis.ne htu)
  have hRemove : U = R.finsetCells \ ((terminals ∪ extraCells) ∪ Finset.univ.biUnion arm) := by
    apply Finset.coe_injective
    rw [show (U : Set (Site 3)) = _ from nativeLandingChart_remove_exact mode F R f L s axis
      (fun t => (X t).native) (fun t => (X t).far) wing p, nativeBentChart_remove_exact, hMode]
    ext x
    simp only [extraCells, Finset.coe_sdiff, Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Set.mem_diff, Set.mem_union, Set.mem_setOf_eq, HalfOpenLatticeBox.mem_finsetCells_iff]
    simp only [terminals, track, U2, V, arm, HalfOpenLatticeBox.mem_finsetCells_iff]
    constructor
    · rintro ⟨⟨hx, hN⟩, hNo⟩
      refine ⟨hx, ?_⟩
      rintro ((ht | ⟨t, (ht | ht) | ht⟩) | ha)
      · exact hN (Or.inl (Or.inl ht))
      · exact hN (Or.inr ⟨t, ht⟩)
      · exact hNo ⟨t, Or.inr ht⟩
      · exact hNo ⟨t, Or.inl ht⟩
      · exact hN (Or.inl (Or.inr ha))
    · rintro ⟨hx, hNo⟩
      refine ⟨⟨hx, ?_⟩, ?_⟩
      · rintro ((ht | ha) | ⟨t, ht⟩)
        · exact hNo (Or.inl (Or.inl ht))
        · exact hNo (Or.inr ha)
        · exact hNo (Or.inl (Or.inr ⟨t, Or.inl (Or.inl ht)⟩))
      · rintro ⟨t, ht | ht⟩
        · exact hNo (Or.inl (Or.inr ⟨t, Or.inr ht⟩))
        · exact hNo (Or.inl (Or.inr ⟨t, Or.inl (Or.inr ht)⟩))
  rw [hRemove, (nativeArms_restoreExterior_exact R.finsetCells terminals extraCells Finset.univ arm core
    hOwn hCore hPair).2]
  congr 1
  ext x
  simp only [extraCells, terminals, core, FixedApertureBentExit.nativePathCore,
    track, U2, V, before, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ((ht | ⟨t, (h | h) | h⟩) | ⟨t, h⟩)
    · exact Or.inl ht
    · exact Or.inr ⟨t, Or.inl (Or.inl (Or.inr h))⟩
    · exact Or.inr ⟨t, Or.inl (Or.inr h)⟩
    · exact Or.inr ⟨t, Or.inr h⟩
    · exact Or.inr ⟨t, Or.inl (Or.inl (Or.inl h))⟩
  · rintro (ht | ⟨t, ((h | h) | h) | h⟩)
    · exact Or.inl (Or.inl ht)
    · exact Or.inr ⟨t, h⟩
    · exact Or.inl (Or.inr ⟨t, Or.inl (Or.inl h)⟩)
    · exact Or.inl (Or.inr ⟨t, Or.inl (Or.inr h)⟩)
    · exact Or.inl (Or.inr ⟨t, Or.inr h⟩)

end ContinuousRectangleTilings
