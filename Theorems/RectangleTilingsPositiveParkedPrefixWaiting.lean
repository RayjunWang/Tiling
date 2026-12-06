import Theorems.RectangleTilingsFixedRunParkingWaitingData
import Theorems.RectangleTilingsScheduledWaitingInventory
import Theorems.RectangleTilingsPrefixArrayStages

/-! Positive real waiting around the active bounded physical inventory
and exactly the already parked source prefix. Original source boxes
need not span the waiting interval. Held array keys and individual
phases are retained by their periodic representatives.
-/

set_option autoImplicit false
set_option maxHeartbeats 10500000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray
open scoped Classical

theorem TwoAxisCondition.exists_positiveParkedPrefixWaiting_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∃ minimum laneMinimum : ℕ, 0 < minimum ∧ 0 < laneMinimum ∧
    ∀ physicalCount arrayCount sourceCount physicalBound arrayBound sourceBound : ℕ, 0 < sourceBound →
    ∃ G L : ℕ, 0 < G ∧ 0 < L ∧
    ∀ {ι κ ζ : Type} (ambient : HalfOpenLatticeBox 4) (I : Finset ι) (B : ι → HalfOpenLatticeBox 4)
      (kind : ι → DirectionalHoleKind movie) (lo : ℤ) (height g0 : ℕ),
    minimum ≤ g0 → 0 < height → (M : ℕ) ∣ height →
    ∀ (V : ScheduledWaitingInventory P ambient I B movie g0 physicalBound G kind lo height)
      (J : Finset κ) (source : κ → PeriodicMovieClip M movie)
      (registry : Finset ζ) (obstacle : ζ → HalfOpenLatticeBox 3) (parkGap margin : ℕ)
      (R : FixedRunParking M movie (projectedLatticeBox ambient movie) J source registry obstacle parkGap margin)
      (birth : κ → ℕ) (step scale : ℕ) (held : ArrayBoundary P movie scale),
    I.card ≤ physicalCount → held.carriers.card ≤ arrayCount → J.card ≤ sourceCount → G ≤ parkGap → G ≤ margin →
    (∀ j, (L : ℤ) ≤ (projectedLatticeBox ambient movie).upper j - (projectedLatticeBox ambient movie).lower j) →
    (∀ p ∈ held.carriers, (arrayFootprint movie (held.atom p) scale).IsNestedIn (projectedLatticeBox ambient movie)) →
    (∀ p ∈ held.carriers, ∀ j, (minimum : ℤ) ≤ (arrayFootprint movie (held.atom p) scale).upper j -
      (arrayFootprint movie (held.atom p) scale).lower j ∧
      (arrayFootprint movie (held.atom p) scale).upper j - (arrayFootprint movie (held.atom p) scale).lower j ≤ (arrayBound : ℤ)) →
    (∀ p ∈ held.carriers, ∀ j,
      ((arrayFootprint movie (held.atom p) scale).lower j = (projectedLatticeBox ambient movie).lower j ∨
        (G : ℤ) ≤ (arrayFootprint movie (held.atom p) scale).lower j - (projectedLatticeBox ambient movie).lower j) ∧
      ((arrayFootprint movie (held.atom p) scale).upper j = (projectedLatticeBox ambient movie).upper j ∨
        (G : ℤ) ≤ (projectedLatticeBox ambient movie).upper j - (arrayFootprint movie (held.atom p) scale).upper j)) →
    (held.carriers : Set (ArrayCarrier P)).Pairwise (fun p q =>
      (arrayFootprint movie (held.atom p) scale).SeparatedBy (arrayFootprint movie (held.atom q) scale) (G : ℤ)) →
    (∀ p ∈ V.active, ∀ q ∈ held.carriers,
      (projectedLatticeBox (B p) movie).SeparatedBy (arrayFootprint movie (held.atom q) scale) (G : ℤ)) →
    (∀ p ∈ V.active, ∃ q ∈ registry, (projectedLatticeBox (B p) movie).IsNestedIn (obstacle q)) →
    (∀ p ∈ held.carriers, ∃ q ∈ registry, (arrayFootprint movie (held.atom p) scale).IsNestedIn (obstacle q)) →
    (∀ p ∈ J, ∀ j, (laneMinimum : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j) →
    (∀ p ∈ J, ∀ j ≠ (source p).normal,
      (source p).footprint.upper j - (source p).footprint.lower j ≤ (sourceBound : ℤ)) →
    (∀ p ∈ J,
      ((source p).footprint.lower (source p).normal = (projectedLatticeBox ambient movie).lower (source p).normal ∨
        (laneMinimum : ℤ) ≤ (source p).footprint.lower (source p).normal - (projectedLatticeBox ambient movie).lower (source p).normal) ∧
      ((source p).footprint.upper (source p).normal = (projectedLatticeBox ambient movie).upper (source p).normal ∨
        (laneMinimum : ℤ) ≤ (projectedLatticeBox ambient movie).upper (source p).normal - (source p).footprint.upper (source p).normal)) →
    let boundary := held.periodicRepresentative M
    let physical := V.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
    let lanes := (FixedRunParking.processedKeys J birth step).biUnion fun p => (R.parked p).footprint.finsetCells
    boundary.PhaseMatched M held ∧ boundary.carriers = held.carriers ∧
      boundary.footprintSupport = held.footprintSupport ∧
      PositiveArrayStage (projectedLatticeBox ambient movie).finsetCells boundary boundary
        (extrudedRegion movie lo height (physical ∪ lanes)) lo height := by
  obtain ⟨threshold, hThreshold, select⟩ := exists_uniform_periodic_rawParkedWaiting_four hP movie
  refine ⟨threshold, hThreshold, ?_⟩
  intro M hM hTM
  obtain ⟨minimum, laneMinimum, hMinimum, hLaneMinimum, select⟩ := select M hM hTM
  refine ⟨minimum, laneMinimum, hMinimum, hLaneMinimum, ?_⟩
  intro physicalCount arrayCount sourceCount physicalBound arrayBound sourceBound hSourceBound
  let oldBound := max physicalBound arrayBound
  obtain ⟨C, hC, fill⟩ := select (physicalCount + arrayCount) sourceCount oldBound sourceBound hSourceBound
  let pad := waitingLanePad M laneMinimum C
  let reach := waitingLaneReach M laneMinimum C sourceBound
  let G := max (6 * C + 1 + 2 * reach) (laneMinimum + (M : ℕ) + pad + 4 * C)
  let L := max (oldBound + 6 * C + 1)
    (sourceBound + 2 * laneMinimum + (M : ℕ) + 2 * (pad + 4 * C) + 1)
  have hGPair : 6 * C + 1 + 2 * reach ≤ G := le_max_left _ _
  have hGWall : laneMinimum + (M : ℕ) + pad + 4 * C ≤ G := le_max_right _ _
  have hGC : C ≤ G := by omega
  have hGNative : 6 * C + 1 ≤ G := by omega
  have hGLane : 6 * C + 1 + reach ≤ G := by omega
  refine ⟨G, L, by omega, by dsimp only [L]; omega, ?_⟩
  intro ι κ ζ ambient I B kind lo height g0 hMin hHeight hPeriod V J source registry obstacle parkGap margin R birth step scale held
    hPhysicalCount hArrayCount hSourceCount hParkGap hMargin hLarge hArrayNest hArrayWidth hArrayWall hArrayPair hPhysicalArray
    hRegistryPhysical hRegistryArray hSourceMin hSourceWidth hSourceWall boundary physical lanes
  let base := projectedLatticeBox ambient movie
  let index := V.active.disjSum held.carriers
  let native := Sum.elim (fun p => projectedLatticeBox (B p) movie) (fun p => arrayFootprint movie (held.atom p) scale)
  let processed := FixedRunParking.processedKeys J birth step
  have hCover (p : ι ⊕ ArrayCarrier P) (hp : p ∈ index) : ∃ q ∈ registry, (native p).IsNestedIn (obstacle q) := by
    cases p with
    | inl p => exact hRegistryPhysical p (Finset.inl_mem_disjSum.mp hp)
    | inr p => exact hRegistryArray p (Finset.inr_mem_disjSum.mp hp)
  have hPair : (index : Set (ι ⊕ ArrayCarrier P)).Pairwise fun p q =>
      (native p).SeparatedBy (native q) (6 * (C : ℤ) + 1) := by
    intro p hp q hq hpq
    have hGap : 6 * (C : ℤ) + 1 ≤ (G : ℤ) := by exact_mod_cast hGNative
    cases p with
    | inl p => cases q with
      | inl q => exact (V.separated (Finset.inl_mem_disjSum.mp hp) (Finset.inl_mem_disjSum.mp hq)
          (fun h => hpq (congrArg Sum.inl h))).lower_gap hGap
      | inr q => exact (hPhysicalArray p (Finset.inl_mem_disjSum.mp hp) q (Finset.inr_mem_disjSum.mp hq)).lower_gap hGap
    | inr p => cases q with
      | inl q =>
          obtain ⟨j, hj⟩ := (hPhysicalArray q (Finset.inl_mem_disjSum.mp hq) p (Finset.inr_mem_disjSum.mp hp)).lower_gap hGap
          exact ⟨j, hj.symm⟩
      | inr q => exact (hArrayPair (Finset.inr_mem_disjSum.mp hp) (Finset.inr_mem_disjSum.mp hq)
          (fun h => hpq (congrArg Sum.inr h))).lower_gap hGap
  have hLaneClear := R.clears_nested_obstacle (6 * C + 1 + reach) (hGLane.trans hParkGap) index native hCover
  have hZero := R.prefix_projected_residual_zero hP hM V.active (fun p => projectedLatticeBox (B p) movie)
    hRegistryPhysical V.projected_neutral birth step
  have hHeldFit (p : ArrayCarrier P) (_ : p ∈ boundary.carriers) : boundary.height p ≤ height :=
    (Nat.mod_lt _ M.pos).le.trans (Nat.le_of_dvd hHeight hPeriod)
  refine ⟨ArrayBoundary.phaseMatched_symm (held.periodicRepresentative_phase M), rfl,
    held.periodicRepresentative_footprintSupport M, ?_⟩
  apply fill base V.active (fun p => projectedLatticeBox (B p) movie) processed R.parked scale boundary
    (Nat.add_le_add (V.count_le.trans hPhysicalCount) hArrayCount)
    ((FixedRunParking.prefix_count_le (I := J) birth step).trans hSourceCount)
    (fun j => (Int.ofNat_le.mpr (le_max_left _ _)).trans (hLarge j))
    (fun j => (Int.ofNat_le.mpr (le_max_right _ _)).trans (hLarge j))
    (by
      intro p hp
      cases p with
      | inl p => exact V.nested p (Finset.inl_mem_disjSum.mp hp)
      | inr p => exact hArrayNest p (Finset.inr_mem_disjSum.mp hp))
    (by
      intro p hp j
      cases p with
      | inl p =>
          have h := V.width p (Finset.inl_mem_disjSum.mp hp) j
          exact ⟨(Int.ofNat_le.mpr hMin).trans h.1, h.2.trans (Int.ofNat_le.mpr (le_max_left _ _))⟩
      | inr p =>
          have h := hArrayWidth p (Finset.inr_mem_disjSum.mp hp) j
          exact ⟨h.1, h.2.trans (Int.ofNat_le.mpr (le_max_right _ _))⟩)
    (by
      intro p hp j
      cases p with
      | inl p => exact (V.lower p (Finset.inl_mem_disjSum.mp hp) j).imp id ((Int.ofNat_le.mpr hGC).trans)
      | inr p => exact (hArrayWall p (Finset.inr_mem_disjSum.mp hp) j).1.imp id ((Int.ofNat_le.mpr hGC).trans))
    (by
      intro p hp j
      cases p with
      | inl p => exact (V.upper p (Finset.inl_mem_disjSum.mp hp) j).imp id ((Int.ofNat_le.mpr hGC).trans)
      | inr p => exact (hArrayWall p (Finset.inr_mem_disjSum.mp hp) j).2.imp id ((Int.ofNat_le.mpr hGC).trans))
    hPair
    (fun p hp => R.nested p (Finset.mem_filter.mp hp).1)
    (fun p hp j => R.parked_minimum laneMinimum hSourceMin p (Finset.mem_filter.mp hp).1 j)
    (by
      intro p hp j hj
      rw [R.parked_width]
      exact hSourceWidth p (Finset.mem_filter.mp hp).1 j hj)
    (fun p hp j => R.waiting_walls laneMinimum C (hGWall.trans hMargin) hSourceWall p (Finset.mem_filter.mp hp).1 j)
    (fun p hp q hq hpq => (R.separated (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hpq).lower_gap
      (Int.ofNat_le.mpr (hGPair.trans hParkGap)))
    (fun p hp q hq => hLaneClear p (Finset.mem_filter.mp hp).1 q hq)
    hZero lo height hPeriod hHeldFit

end ContinuousRectangleTilings
