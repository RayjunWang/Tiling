import Theorems.RectangleTilingsStationaryArrayHold
import Theorems.RectangleTilingsLiteralArrayStages

/-! The exact array join can include an arbitrary intervening
period-multiple time interval. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000

namespace ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem above_append_wait (A : ArrayBoundary P movie scale) (start : ℤ) (height wait : ℕ)
    (hFit : ∀ p ∈ A.carriers, A.height p ≤ height) :
    A.above start (height + wait) =
      A.above start height ∪ extrudedRegion movie (start + (height : ℤ)) wait A.footprintSupport := by
  let footprints (p : ArrayCarrier P) := (arrayFootprint movie (A.atom p) scale).finsetCells
  have hPart (p : ArrayCarrier P) (hp : p ∈ A.carriers) :
      extrudedRegion movie (start + (A.height p : ℤ)) (height + wait - A.height p) (footprints p) =
        extrudedRegion movie (start + (A.height p : ℤ)) (height - A.height p) (footprints p) ∪
          extrudedRegion movie (start + (height : ℤ)) wait (footprints p) := by
    have hh := hFit p hp
    have hEq : start + (A.height p : ℤ) + ((height - A.height p : ℕ) : ℤ) = start + (height : ℤ) := by
      rw [Nat.cast_sub hh]
      ring
    rw [show height + wait - A.height p = height - A.height p + wait by omega]
    have h := (extrudedRegion_append movie (footprints p) (start + (A.height p : ℤ)) (height - A.height p) wait).2
    rw [hEq] at h
    exact h.symm
  change (A.carriers.biUnion fun p => extrudedRegion movie (start + (A.height p : ℤ))
      (height + wait - A.height p) (footprints p)) =
    (A.carriers.biUnion fun p => extrudedRegion movie (start + (A.height p : ℤ))
      (height - A.height p) (footprints p)) ∪
      extrudedRegion movie (start + (height : ℤ)) wait (A.carriers.biUnion footprints)
  rw [extrudedRegion_biUnion]
  ext u
  simp only [Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hu⟩
    rw [hPart p hp] at hu
    exact (Finset.mem_union.mp hu).imp (fun h => ⟨p, hp, h⟩) (fun h => ⟨p, hp, h⟩)
  · rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩)
    · exact ⟨p, hp, by rw [hPart p hp]; exact Finset.mem_union_left _ hu⟩
    · exact ⟨p, hp, by rw [hPart p hp]; exact Finset.mem_union_right _ hu⟩

theorem whole_columns_periodic_positive (A : ArrayBoundary P movie scale) (M wait : ℕ) (start : ℤ)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ M) (hWait : M ∣ wait) :
    FiniteRegionTiling P (extrudedRegion movie start wait A.footprintSupport) := by
  change FiniteRegionTiling P (extrudedRegion movie start wait
    (A.carriers.biUnion fun p => (arrayFootprint movie (A.atom p) scale).finsetCells))
  rw [extrudedRegion_biUnion]
  apply FiniteRegionTiling.biUnion
  · intro p hp q hq hn
    exact extrudedRegion_disjoint movie start wait (A.disjoint hp hq hn)
  · intro p hp
    rw [extrudedRegion_box]
    exact arrayPeriodicJoin_positive M movie (A.atom p) scale start wait
      (hM p.1.val p.1.property) hWait

theorem PhaseMatched.join_charge_across_periodic_wait {M height wait : ℕ}
    {A B : ArrayBoundary P movie scale} (h : A.PhaseMatched M B) (start : ℤ)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ M) (hH : M ∣ height) (hWait : M ∣ wait)
    (hFit : ∀ p ∈ A.carriers, A.height p ≤ height) :
    finiteRegionCharge P (A.above start height) +
      finiteRegionCharge P (B.below (start + ((height + wait : ℕ) : ℤ))) = 0 := by
  let cut := start + (height : ℤ)
  let finish := start + ((height + wait : ℕ) : ℤ)
  let tail := A.above start height
  let gap := extrudedRegion movie cut wait A.footprintSupport
  let head := B.below finish
  have hJoin := h.join_positive hM (dvd_add hH hWait) (fun p hp => (hFit p hp).trans (Nat.le_add_right _ _)) start
  rw [A.above_append_wait start height wait hFit] at hJoin
  have hTail : tail ⊆ extrudedRegion movie start height A.footprintSupport := by
    apply above_subset (start := start)
    intro p hp
    refine ⟨hFit p hp, ?_⟩
    change _ ⊆ A.carriers.biUnion (fun q => (arrayFootprint movie (A.atom q) scale).finsetCells)
    exact Finset.subset_biUnion_of_mem (fun q => (arrayFootprint movie (A.atom q) scale).finsetCells) hp
  have hTG : Disjoint tail gap :=
    (extrudedRegion_append movie A.footprintSupport start height wait).1.mono_left hTail
  have hAll : Disjoint (tail ∪ gap) head := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
    have hl := ((mem_extrudedRegion _ _ _ _ _).mp hv).1
    change finish ≤ u movie at hl
    rcases Finset.mem_union.mp hu with hu | hu
    · have hh := ((mem_extrudedRegion _ _ _ _ _).mp (hTail hu)).2.1
      unfold finish at hl
      push_cast at hl
      omega
    · have hh := ((mem_extrudedRegion _ _ _ _ _).mp hu).2.1
      change u movie < cut + (wait : ℤ) at hh
      unfold cut at hh
      unfold finish at hl
      push_cast at hl
      omega
  have hQ := hJoin.charge_eq_zero
  change finiteRegionCharge P ((tail ∪ gap) ∪ head) = 0 at hQ
  have hGap := (A.whole_columns_periodic_positive M wait cut hM hWait).charge_eq_zero
  change finiteRegionCharge P gap = 0 at hGap
  rw [finiteRegionCharge_union _ _ _ hAll, finiteRegionCharge_union _ _ _ hTG, hGap, add_zero] at hQ
  exact hQ

end ContinuousRectangleTilings.ProjectedArray.ArrayBoundary
