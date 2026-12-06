import Theorems.RectangleTilingsScheduledWaitingReadback

/-! A positive waiting cell of the physical movie, with actual source
lanes and original array keys, from uniform geometric thresholds. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

/-- A genuine common movie time forces the original separating axis
to be transverse, with the full literal gap unchanged. -/
theorem HalfOpenLatticeBox.SeparatedBy.projected_at_common_time
    {B C : HalfOpenLatticeBox 4} {gap : ℤ} (h : B.SeparatedBy C gap) (hGap : 0 ≤ gap)
    (movie : Fin 4) (z : ℤ)
    (hB : B.lower movie ≤ z ∧ z < B.upper movie)
    (hC : C.lower movie ≤ z ∧ z < C.upper movie) :
    (projectedLatticeBox B movie).SeparatedBy (projectedLatticeBox C movie) gap := by
  obtain ⟨j, hj⟩ := h
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
  · rcases hj with hj | hj <;> omega
  · exact ⟨j, hj⟩

namespace ProjectedArray

open scoped Classical

variable {P : Finset (Box 4)}

/-- The waiting-gap compiler consumes the constructed active inventory,
the unchanged original source lanes, and the exact array boundary.
The remaining geometric inputs concern actual protected arrays and
source lanes; physical-column bounds, wall gaps, and separation are
read from the original scheduled inventory. -/
theorem exists_uniform_scheduledWaitingStage_four (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum laneMinimum : ℕ, 0 < minimum ∧ 0 < laneMinimum ∧
    ∀ physicalCount arrayCount laneCount physicalBound arrayBound laneBound : ℕ, 0 < laneBound →
    ∃ G L : ℕ, 0 < G ∧ 0 < L ∧
    ∀ {ι κ : Type} (ambient : HalfOpenLatticeBox 4) (I : Finset ι)
      (hole : ι → HalfOpenLatticeBox 4) (kind : ι → DirectionalHoleKind movie)
      (lo : ℤ) (height g0 : ℕ),
    minimum ≤ g0 → 0 < height → (M : ℕ) ∣ height → laneMinimum ≤ height →
    ∀ W : ScheduledWaitingInventory P ambient I hole movie g0 physicalBound G kind lo height,
    ∀ (J : Finset κ) (source : κ → PeriodicMovieClip M movie) (scale : ℕ) (A : ArrayBoundary P movie scale),
    I.card ≤ physicalCount → A.carriers.card ≤ arrayCount → J.card ≤ laneCount →
    (∀ j : Fin 3, (L : ℤ) ≤ (projectedLatticeBox ambient movie).upper j -
      (projectedLatticeBox ambient movie).lower j) →
    (∀ p ∈ A.carriers, (arrayFootprint movie (A.atom p) scale).IsNestedIn (projectedLatticeBox ambient movie)) →
    (∀ p ∈ A.carriers, ∀ j, (minimum : ℤ) ≤ (arrayFootprint movie (A.atom p) scale).upper j -
      (arrayFootprint movie (A.atom p) scale).lower j ∧
      (arrayFootprint movie (A.atom p) scale).upper j - (arrayFootprint movie (A.atom p) scale).lower j ≤ (arrayBound : ℤ)) →
    (∀ p ∈ A.carriers, ∀ j,
      ((arrayFootprint movie (A.atom p) scale).lower j = (projectedLatticeBox ambient movie).lower j ∨
        (G : ℤ) ≤ (arrayFootprint movie (A.atom p) scale).lower j - (projectedLatticeBox ambient movie).lower j) ∧
      ((arrayFootprint movie (A.atom p) scale).upper j = (projectedLatticeBox ambient movie).upper j ∨
        (G : ℤ) ≤ (projectedLatticeBox ambient movie).upper j - (arrayFootprint movie (A.atom p) scale).upper j)) →
    ((A.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (A.atom p) scale).SeparatedBy (arrayFootprint movie (A.atom q) scale) (G : ℤ)) →
    (∀ p ∈ W.active, ∀ q ∈ A.carriers,
      (projectedLatticeBox (hole p) movie).SeparatedBy (arrayFootprint movie (A.atom q) scale) (G : ℤ)) →
    (∀ q ∈ J, (source q).box.IsNestedIn ambient) →
    (∀ q ∈ J, (source q).start ≤ lo ∧ lo + (height : ℤ) ≤ (source q).start + (source q).width) →
    (∀ q ∈ J, ∀ j, (laneMinimum : ℤ) ≤ (source q).footprint.upper j - (source q).footprint.lower j) →
    (∀ q ∈ J, ∀ j ≠ (source q).normal,
      (source q).footprint.upper j - (source q).footprint.lower j ≤ (laneBound : ℤ)) →
    (∀ q ∈ J, ∀ j,
      let need : ℕ := if j = (source q).normal then laneMinimum else G
      ((source q).footprint.lower j = (projectedLatticeBox ambient movie).lower j ∨
        (need : ℤ) ≤ (source q).footprint.lower j - (projectedLatticeBox ambient movie).lower j) ∧
      ((source q).footprint.upper j = (projectedLatticeBox ambient movie).upper j ∨
        (need : ℤ) ≤ (projectedLatticeBox ambient movie).upper j - (source q).footprint.upper j)) →
    ((J : Set κ).Pairwise fun q r => (source q).box.SeparatedBy (source r).box (G : ℤ)) →
    (∀ q ∈ J, ∀ p ∈ W.active, (source q).box.SeparatedBy (hole p) (G : ℤ)) →
    (∀ q ∈ J, ∀ p ∈ A.carriers,
      (source q).footprint.SeparatedBy (arrayFootprint movie (A.atom p) scale) (G : ℤ)) →
    (∀ p ∈ A.carriers, A.height p ≤ height) →
    PositiveArrayStage (projectedLatticeBox ambient movie).finsetCells A A
      (((I.biUnion fun p => (hole p).finsetCells) ∪ J.biUnion (fun q => (source q).box.finsetCells)) ∩
        extrudedRegion movie lo height (projectedLatticeBox ambient movie).finsetCells) lo height := by
  obtain ⟨D, hD, fill⟩ := exists_uniform_rawParkedWaiting_four hP movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, laneMinimum, hMinimum, hLaneMinimum, fill⟩ := fill M hM hDM
  refine ⟨minimum, laneMinimum, hMinimum, hLaneMinimum,
    fun physicalCount arrayCount laneCount physicalBound arrayBound laneBound hLaneBound => ?_⟩
  let oldBound := max physicalBound arrayBound
  obtain ⟨C, hC, fill⟩ := fill (physicalCount + arrayCount) laneCount oldBound laneBound hLaneBound
  let pad := waitingLanePad M laneMinimum C
  let reach := waitingLaneReach M laneMinimum C laneBound
  let G := max (6 * C + 1 + 2 * reach) (laneMinimum + (M : ℕ) + pad + 4 * C)
  let L := max (oldBound + 6 * C + 1)
    (laneBound + 2 * laneMinimum + (M : ℕ) + 2 * (pad + 4 * C) + 1)
  have hG1 : 6 * C + 1 + 2 * reach ≤ G := le_max_left _ _
  have hG2 : laneMinimum + (M : ℕ) + pad + 4 * C ≤ G := le_max_right _ _
  have hGC : C ≤ G := by omega
  refine ⟨G, L, by omega, by dsimp only [L]; omega, ?_⟩
  intro ι κ ambient I hole kind lo height g0 hMin hHeight hPeriod hLaneHeight W J source scale A
    hPhysicalCount hArrayCount hJ hRoom hArrayNest hArrayWidth hArrayWall hArrayPair hCross
    hSourceNest hContinues hSourceMin hSourceWidth hSourceWall hSourcePair hSourcePhysical hSourceArray hHeights
  let base := projectedLatticeBox ambient movie
  have hTime (q : κ) (hq : q ∈ J) :
      (source q).box.lower movie ≤ lo ∧ lo < (source q).box.upper movie := by
    have h := hContinues q hq
    simp only [PeriodicMovieClip.box, extrudedBox, Fin.insertNth_apply_same]
    have hh : (0 : ℤ) < height := Int.natCast_pos.mpr hHeight
    omega
  have hPhysicalTime (p : ι) (hp : p ∈ W.active) :
      (hole p).lower movie ≤ lo ∧ lo < (hole p).upper movie :=
    (W.active_iff p (W.subset hp) lo le_rfl (by have h : (0 : ℤ) < height := Int.natCast_pos.mpr hHeight; omega)).mpr hp
  have hLaneNest (q : κ) (hq : q ∈ J) : (source q).footprint.IsNestedIn base := by
    intro j
    simpa only [base, projectedLatticeBox, Fin.removeNth, PeriodicMovieClip.box,
      extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hSourceNest q hq (movie.succAbove j)
  have hLanePair : (J : Set κ).Pairwise fun q r =>
      (source q).footprint.SeparatedBy (source r).footprint (G : ℤ) := by
    intro q hq r hr hqr
    have h := (hSourcePair hq hr hqr).projected_at_common_time (Int.natCast_nonneg _) movie lo (hTime q hq) (hTime r hr)
    simpa only [projectedLatticeBox, Fin.removeNth, PeriodicMovieClip.box,
      extrudedBox_transverse_lower, extrudedBox_transverse_upper, HalfOpenLatticeBox.SeparatedBy] using h
  have hLanePhysical (q : κ) (hq : q ∈ J) (p : ι) (hp : p ∈ W.active) :
      (source q).footprint.SeparatedBy (projectedLatticeBox (hole p) movie) (G : ℤ) := by
    have h := (hSourcePhysical q hq p hp).projected_at_common_time (Int.natCast_nonneg _) movie lo
      (hTime q hq) (hPhysicalTime p hp)
    simpa only [projectedLatticeBox, Fin.removeNth, PeriodicMovieClip.box,
      extrudedBox_transverse_lower, extrudedBox_transverse_upper, HalfOpenLatticeBox.SeparatedBy] using h
  have hInside (q : κ) (hq : q ∈ J) : (source q).footprint.finsetCells ⊆
      base.finsetCells \ W.active.biUnion (fun p => (projectedLatticeBox (hole p) movie).finsetCells) := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨(hLaneNest q hq).finsetCells_subset hx, ?_⟩
    intro hy
    obtain ⟨p, hp, hy⟩ := Finset.mem_biUnion.mp hy
    exact Finset.disjoint_left.mp ((hLanePhysical q hq p hp).disjoint_finsetCells (Int.natCast_nonneg _)) hx hy
  obtain ⟨hReadback, _, hZero⟩ := W.with_unchanged_source_lanes hP M hM J source hInside
    (fun q hq r hr hqr => (hLanePair hq hr hqr).disjoint_finsetCells (Int.natCast_nonneg _)) hContinues
  have weaken {B Q : HalfOpenLatticeBox 3} {k : ℕ} (hk : k ≤ G)
      (h : B.SeparatedBy Q (G : ℤ)) : B.SeparatedBy Q (k : ℤ) := by
    obtain ⟨j, hs | hs⟩ := h
    · exact ⟨j, Or.inl (by have hc := Int.ofNat_le.mpr hk; omega)⟩
    · exact ⟨j, Or.inr (by have hc := Int.ofNat_le.mpr hk; omega)⟩
  have hNativeSep : ((W.active.disjSum A.carriers : Finset (ι ⊕ ArrayCarrier P)) : Set (ι ⊕ ArrayCarrier P)).Pairwise
      (fun p q =>
        (Sum.elim (fun p => projectedLatticeBox (hole p) movie) (fun p => arrayFootprint movie (A.atom p) scale) p).SeparatedBy
          (Sum.elim (fun p => projectedLatticeBox (hole p) movie) (fun p => arrayFootprint movie (A.atom p) scale) q)
          (6 * (C : ℤ) + 1)) := by
    intro p hp q hq hpq
    have hSmall : 6 * C + 1 ≤ G := by omega
    have hs : ((6 * C + 1 : ℕ) : ℤ) = 6 * (C : ℤ) + 1 := by push_cast; rfl
    rw [← hs]
    cases p with
    | inl p =>
      have hp := Finset.inl_mem_disjSum.mp hp
      cases q with
      | inl q => exact weaken hSmall (W.separated hp (Finset.inl_mem_disjSum.mp hq) (fun he => hpq (congrArg Sum.inl he)))
      | inr q => exact weaken hSmall (hCross p hp q (Finset.inr_mem_disjSum.mp hq))
    | inr p =>
      have hp := Finset.inr_mem_disjSum.mp hp
      cases q with
      | inl q =>
        obtain ⟨j, hj⟩ := weaken hSmall (hCross q (Finset.inl_mem_disjSum.mp hq) p hp)
        exact ⟨j, hj.symm⟩
      | inr q => exact weaken hSmall (hArrayPair hp (Finset.inr_mem_disjSum.mp hq) (fun he => hpq (congrArg Sum.inr he)))
  have hStage := fill base W.active (fun p => projectedLatticeBox (hole p) movie) J source scale A
    (Nat.add_le_add (W.count_le.trans hPhysicalCount) hArrayCount) hJ
    (fun j => (Int.ofNat_le.mpr (le_max_left _ _)).trans (hRoom j))
    (fun j => (Int.ofNat_le.mpr (le_max_right _ _)).trans (hRoom j))
    (by
      intro p hp
      cases p with
      | inl p => exact W.nested p (Finset.inl_mem_disjSum.mp hp)
      | inr p => exact hArrayNest p (Finset.inr_mem_disjSum.mp hp))
    (by
      intro p hp j
      cases p with
      | inl p =>
        have h := W.width p (Finset.inl_mem_disjSum.mp hp) j
        exact ⟨(Int.ofNat_le.mpr hMin).trans h.1, h.2.trans (Int.ofNat_le.mpr (le_max_left _ _))⟩
      | inr p =>
        have h := hArrayWidth p (Finset.inr_mem_disjSum.mp hp) j
        exact ⟨h.1, h.2.trans (Int.ofNat_le.mpr (le_max_right _ _))⟩)
    (by
      intro p hp j
      cases p with
      | inl p => exact (W.lower p (Finset.inl_mem_disjSum.mp hp) j).imp id (fun h => (Int.ofNat_le.mpr hGC).trans h)
      | inr p => exact ((hArrayWall p (Finset.inr_mem_disjSum.mp hp) j).1).imp id (fun h => (Int.ofNat_le.mpr hGC).trans h))
    (by
      intro p hp j
      cases p with
      | inl p => exact (W.upper p (Finset.inl_mem_disjSum.mp hp) j).imp id (fun h => (Int.ofNat_le.mpr hGC).trans h)
      | inr p => exact ((hArrayWall p (Finset.inr_mem_disjSum.mp hp) j).2).imp id (fun h => (Int.ofNat_le.mpr hGC).trans h))
    hNativeSep hLaneNest hSourceMin hSourceWidth
    (by
      intro q hq j
      have h := hSourceWall q hq j
      by_cases hj : j = (source q).normal
      · simpa only [if_pos hj] using h
      · simp only [if_neg hj] at h ⊢
        exact ⟨h.1.imp id (fun h => (Int.ofNat_le.mpr hG2).trans h),
          h.2.imp id (fun h => (Int.ofNat_le.mpr hG2).trans h)⟩)
    (fun q hq r hr hqr => weaken hG1 (hLanePair hq hr hqr))
    (by
      intro q hq p hp
      have hSmall : 6 * C + 1 + reach ≤ G := by omega
      cases p with
      | inl p => exact weaken hSmall (hLanePhysical q hq p (Finset.inl_mem_disjSum.mp hp))
      | inr p => exact weaken hSmall (hSourceArray q hq p (Finset.inr_mem_disjSum.mp hp)))
    hZero lo height hPeriod hLaneHeight hHeights
  rw [hReadback] at hStage
  exact hStage

end ProjectedArray
end ContinuousRectangleTilings
