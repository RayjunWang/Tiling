import Theorems.RectangleTilingsProjectedSliceBalance
import Theorems.RectangleTilingsProjectedPositiveLift

/-!
# Literal slice balance of distinct orientation streams

The transverse coefficients of each literal slice detect only the streams
normal to that slice. Other orientations vanish by the three-dimensional
single-axis annihilator. Arbitrary finite footprints and signed multiplicities
are permitted; no placement or disjointness assumption is needed for this
algebraic separation.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

theorem projectedSliceChargeHom_transverse_coordinate (P : Finset (Box 4))
    (j : Fin 4) (k : Fin 3) :
    projectedSliceChargeHom P j (chargeCoordinate P (j.succAbove k) : RectangleChargeRing P) =
      AddMonoidAlgebra.singleZeroRingHom
        (chargeCoordinate (ContinuousRectangleTilings.deleteAxisPalette P j) k : RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P j)) := by
  change projectedSliceLaurentHom P j (latticeMonomial (Pi.single (j.succAbove k) 1)) = _
  rw [← insertZeroSite_single, projectedSliceLaurentHom_monomial, insertZeroSite_apply_normal]
  have he : Fin.removeNth j (insertZeroSite j (Pi.single k 1)) = Pi.single k 1 := by
    funext l
    exact insertZeroSite_apply_transverse j (Pi.single k 1) l
  rw [he]
  rfl

theorem finiteRegionCharge_extruded_factor (P : Finset (Box 4)) (i : Fin 4)
    (a : ℤ) (L : ℕ) (hL : ∀ R ∈ P, (R i : ℕ) ∣ L) (F : Finset (Site 3)) :
    finiteRegionCharge P (extrudedRegion i a L F) =
      intervalFactorCharge (chargeCoordinate P i) a L *
        insertedLaurentCharge P i (∑ u ∈ F, latticeMonomial u) := by
  rw [← projectedExtrusionChargeMap_finiteRegion P i a L hL F]
  have hf : finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P i) F =
      Ideal.Quotient.mk (rectangleChargeIdeal (ContinuousRectangleTilings.deleteAxisPalette P i))
        (∑ u ∈ F, latticeMonomial u) := by rw [finiteRegionCharge, map_sum]
  rw [hf, projectedExtrusionChargeMap_mk]

/-- A stream in another normal orientation disappears from the complete
Laurent-valued transverse-slice charge, before any height is selected. -/
theorem TwoAxisCondition.projectedSliceChargeHom_extruded_off_normal
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (i j : Fin 4) (hij : i ≠ j) (a : ℤ) (L : ℕ) (hML : M ∣ L)
    (F : Finset (Site 3)) :
    projectedSliceChargeHom P j (finiteRegionCharge P (extrudedRegion i a L F)) = 0 := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij
  have hproj : ∀ R ∈ ContinuousRectangleTilings.deleteAxisPalette P j, ∀ l : Fin 3, (R l : ℕ) ∣ M := by
    intro R hR l
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hR
    exact hM S hS (j.succAbove l)
  have hMzero := (hP.deleteAxisPalette j).singleAxisCharge_eq_zero k M hproj
  have hLzero : geometricFactor
      (chargeCoordinate (ContinuousRectangleTilings.deleteAxisPalette P j) k : RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P j)) L = 0 := by
    obtain ⟨c, hc⟩ := geometricFactor_dvd_of_dvd
      (chargeCoordinate (ContinuousRectangleTilings.deleteAxisPalette P j) k : RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P j)) hML
    rw [hc, hMzero, zero_mul]
  have hfactor : projectedSliceChargeHom P j
      (geometricFactor (chargeCoordinate P i : RectangleChargeRing P) L) = 0 := by
    rw [← hk, map_geometricFactor, projectedSliceChargeHom_transverse_coordinate,
      ← map_geometricFactor, hLzero, map_zero]
  rw [finiteRegionCharge_extruded_factor P i a L
    (fun R hR => (hM R hR i).trans hML), map_mul]
  unfold intervalFactorCharge
  rw [map_mul, hfactor, mul_zero, zero_mul]

/-- Every actual off-normal slice has zero projected charge, even when the
finite transverse footprint is arbitrarily clipped. -/
theorem TwoAxisCondition.projectedSlice_extruded_off_normal
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (i j : Fin 4) (hij : i ≠ j) (a z : ℤ) (L : ℕ) (hML : M ∣ L)
    (F : Finset (Site 3)) :
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j)
      (projectedRegionSlice j z (extrudedRegion i a L F)) = 0 := by
  rw [← projectedSliceChargeMap_finiteRegion]
  change projectedSliceChargeHom P j (finiteRegionCharge P (extrudedRegion i a L F)) z = 0
  rw [hP.projectedSliceChargeHom_extruded_off_normal M hM i j hij a L hML F]
  rfl

theorem projectedSliceChargeMap_extruded_same (P : Finset (Box 4))
    (i : Fin 4) (a z : ℤ) (L : ℕ) (F : Finset (Site 3)) :
    projectedSliceChargeMap P i z (finiteRegionCharge P (extrudedRegion i a L F)) =
      if a ≤ z ∧ z < a + (L : ℤ) then finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P i) F else 0 := by
  rw [projectedSliceChargeMap_finiteRegion]
  by_cases h : a ≤ z ∧ z < a + (L : ℤ)
  · rw [if_pos h]
    congr 1
    ext v
    exact (mem_projectedRegionSlice_extrudedRegion i a z L F v).trans (and_iff_right h)
  · rw [if_neg h]
    have hempty : projectedRegionSlice i z (extrudedRegion i a L F) = ∅ := by
      ext v
      simp only [mem_projectedRegionSlice_extrudedRegion, Finset.notMem_empty, iff_false,
        not_and]
      exact fun hz => (h hz).elim
    rw [hempty]
    simp [finiteRegionCharge]

/-- The streams of the selected orientation present at the exact integer
height, tested using their given half-open literal intervals. -/
def activeNormalStreams {ι : Type*} (streams : Finset ι) (normal : ι → Fin 4)
    (start : ι → ℤ) (len : ι → ℕ) (j : Fin 4) (z : ℤ) : Finset ι :=
  streams.filter fun r => normal r = j ∧ start r ≤ z ∧ z < start r + (len r : ℤ)

/-- Whole-charge neutrality forces literal footprint neutrality separately
for every orientation and every height. Signed copies need not be disjoint. -/
theorem TwoAxisCondition.signed_streams_slice_balance {ι : Type*}
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (streams : Finset ι) (normal : ι → Fin 4) (start : ι → ℤ) (len : ι → ℕ)
    (base : ι → Finset (Site 3)) (coeff : ι → ℤ)
    (hlen : ∀ r ∈ streams, M ∣ len r)
    (hzero : (∑ r ∈ streams, coeff r •
      finiteRegionCharge P (extrudedRegion (normal r) (start r) (len r) (base r))) = 0)
    (j : Fin 4) (z : ℤ) :
    (∑ r ∈ activeNormalStreams streams normal start len j z,
      coeff r • finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j) (base r)) = 0 := by
  classical
  have h := congrArg (projectedSliceChargeMap P j z) hzero
  rw [map_sum, map_zero] at h
  rw [activeNormalStreams, Finset.sum_filter]
  calc
    _ = ∑ r ∈ streams, projectedSliceChargeMap P j z
        (coeff r • finiteRegionCharge P
          (extrudedRegion (normal r) (start r) (len r) (base r))) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [map_zsmul]
      by_cases hn : normal r = j
      · rw [hn, projectedSliceChargeMap_extruded_same]
        by_cases hz : start r ≤ z ∧ z < start r + (len r : ℤ)
        · simp [hz]
        · simp [hz]
      · have hz := hP.projectedSlice_extruded_off_normal M hM (normal r) j hn
          (start r) z (len r) (hlen r hr) (base r)
        rw [projectedSliceChargeMap_finiteRegion, hz]
        simp [hn]
    _ = 0 := h

/-- For a disjoint packet of actual regions, neutrality of its literal
union gives the corresponding unsigned orientation balance. -/
theorem TwoAxisCondition.disjoint_streams_slice_balance {ι : Type*}
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (streams : Finset ι) (normal : ι → Fin 4) (start : ι → ℤ) (len : ι → ℕ)
    (base : ι → Finset (Site 3)) (hlen : ∀ r ∈ streams, M ∣ len r)
    (hdisj : (streams : Set ι).PairwiseDisjoint
      (fun r => extrudedRegion (normal r) (start r) (len r) (base r)))
    (hzero : finiteRegionCharge P
      (streams.biUnion (fun r => extrudedRegion (normal r) (start r) (len r) (base r))) = 0)
    (j : Fin 4) (z : ℤ) :
    (∑ r ∈ activeNormalStreams streams normal start len j z,
      finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j) (base r)) = 0 := by
  have hsum : (∑ r ∈ streams, finiteRegionCharge P
      (extrudedRegion (normal r) (start r) (len r) (base r))) = 0 := by
    rw [← hzero]
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion hdisj]
  simpa only [one_zsmul] using hP.signed_streams_slice_balance M hM streams normal start len
    base (fun _ => (1 : ℤ)) hlen (by simpa only [one_zsmul] using hsum) j z

/-- At every literal height the ending charge of one orientation equals
its starting charge. No bounds on a surrounding collector are needed. -/
theorem TwoAxisCondition.signed_streams_event_balance {ι : Type*}
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (streams : Finset ι) (normal : ι → Fin 4) (start : ι → ℤ) (len : ι → ℕ)
    (base : ι → Finset (Site 3)) (coeff : ι → ℤ)
    (hlen : ∀ r ∈ streams, M ∣ len r)
    (hzero : (∑ r ∈ streams, coeff r •
      finiteRegionCharge P (extrudedRegion (normal r) (start r) (len r) (base r))) = 0)
    (j : Fin 4) (z : ℤ) :
    (∑ r ∈ streams.filter (fun r => normal r = j ∧ start r + (len r : ℤ) = z ∧ 0 < len r),
      coeff r • finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j) (base r)) =
    (∑ r ∈ streams.filter (fun r => normal r = j ∧ start r = z ∧ 0 < len r),
      coeff r • finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j) (base r)) := by
  classical
  let before := activeNormalStreams streams normal start len j (z - 1)
  let after := activeNormalStreams streams normal start len j z
  let common := before ∩ after
  let f r := coeff r • finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j) (base r)
  have hb : (∑ r ∈ before, f r) = 0 :=
    hP.signed_streams_slice_balance M hM streams normal start len base coeff hlen hzero j (z - 1)
  have ha : (∑ r ∈ after, f r) = 0 :=
    hP.signed_streams_slice_balance M hM streams normal start len base coeff hlen hzero j z
  have hcutB : before \ common = streams.filter
      (fun r => normal r = j ∧ start r + (len r : ℤ) = z ∧ 0 < len r) := by
    ext r
    simp only [before, after, common, activeNormalStreams, Finset.mem_filter,
      Finset.mem_inter, Finset.mem_sdiff]
    by_cases hr : r ∈ streams <;> by_cases hn : normal r = j
    · simp only [hr, hn, true_and]
      omega
    · simp [hn]
    · simp [hr]
    · simp [hr]
  have hcutA : after \ common = streams.filter
      (fun r => normal r = j ∧ start r = z ∧ 0 < len r) := by
    ext r
    simp only [before, after, common, activeNormalStreams, Finset.mem_filter,
      Finset.mem_inter, Finset.mem_sdiff]
    by_cases hr : r ∈ streams <;> by_cases hn : normal r = j
    · simp only [hr, hn, true_and]
      omega
    · simp [hn]
    · simp [hr]
    · simp [hr]
  rw [← hcutB, ← hcutA]
  change (∑ r ∈ before \ common, f r) = ∑ r ∈ after \ common, f r
  apply add_right_cancel (b := ∑ r ∈ common, f r)
  rw [Finset.sum_sdiff Finset.inter_subset_left, Finset.sum_sdiff Finset.inter_subset_right, hb, ha]

end ContinuousRectangleTilings
