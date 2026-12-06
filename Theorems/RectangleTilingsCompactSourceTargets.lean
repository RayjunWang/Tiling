import Theorems.RectangleTilingsOriginalRunSourceTargets

/-!
# Actual compact source targets from the complete finite key

The bounded core is kept at its literal position relative to the actual
request anchor. Its vector uses actual coarse-owner assignment, rather
than intersection with an arbitrary unverified owner box.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

def normalizedRelativeRegionVector {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (P : Finset (Box d))
    (x : FreeBinaryShift d) (p : Site d) (U : Finset (Site d))
    (H : HalfOpenLatticeBox d) : RectangleChargeRing P :=
  normalizedActualCarrierVector F x P p (U.image (fun z => p + z)) (H.translate p)

theorem normalizedRelativeRegionVector_congr {d nearFactor gap W L : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (P : Finset (Box d))
    {x y : FreeBinaryShift d} {p q : Site d}
    (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (U : Finset (Site d)) (hU : ∀ z ∈ U, z ∈ latticeCube d W)
    (hW : W ≤ L) (H : HalfOpenLatticeBox d) :
    normalizedRelativeRegionVector F P x p U H = normalizedRelativeRegionVector F P y q U H := by
  have hnear : ∀ z ∈ U.image (fun w => p + w), CoordinateDistLE L z p := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    intro i
    have hb := (mem_latticeCube w).mp (hU w hw) i
    have hl : (W : ℤ) ≤ L := by exact_mod_cast hW
    simpa only [Pi.add_apply, add_sub_cancel_left] using hb.trans hl
  have h := normalizedActualCarrierVector_transport F he P (U.image (fun z => p + z))
    (H.translate p) hnear
  have hregion : (U.image (fun z => p + z)).image (fun z => q - p + z) = U.image (fun z => q + z) := by
    rw [siteImage_translate_add, sub_add_cancel]
  have howner : (H.translate p).translate (q - p) = H.translate q := by
    rw [HalfOpenLatticeBox.translate_add, sub_add_cancel]
  rw [hregion, howner] at h
  exact h.symm

section

variable {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}

def relativeCompactCoreRegion (c : RunCandidateCoordinates R)
    (data : WholeClassRunTuple P R M base h0 A window N) : Finset (Site 4) :=
  (runGeometryBox (c.source.lower + data.family.origin) data.template.core).finsetCells

theorem relativeCompactCoreRegion_atAnchor (c : RunCandidateCoordinates R)
    (data : WholeClassRunTuple P R M base h0 A window N) (p : Site 4) :
    (relativeCompactCoreRegion c data).image (fun z => p + z) =
      runGeometryCells (runGeometryBox (p + c.source.lower + data.family.origin) data.template.core) := by
  rw [relativeCompactCoreRegion, runGeometryCells_eq_finsetCells_palette,
    ← HalfOpenLatticeBox.finsetCells_translate_image]
  congr 1
  ext i <;> simp only [runGeometryBox, HalfOpenLatticeBox.translate, Pi.add_apply] <;> omega

theorem relativeCompactCoreRegion_bound {nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (margin : ℕ)
    (p : Site 4) {code : ℕ} (c : RunCandidateCoordinates R)
    (data : WholeClassRunTuple P R M base h0 A window N)
    (hcandidate : code ∈ actualRunCandidateCodes F R reach margin x p)
    (hdecode : decodeRunCandidateCoordinates R code = some c)
    (hcore : c.IsChosenCompactCore (some data)) :
    ∀ z ∈ relativeCompactCoreRegion c data,
      z ∈ latticeCube 4 (3 * F.scale + (base + M + h0)) := by
  have howner := chosen_compact_core_owner_readback F x margin p (data := data) hcandidate hdecode hcore
  intro z hz
  have hz' := ((runGeometryBox (c.source.lower + data.family.origin) data.template.core).mem_finsetCells_iff z).mp hz
  apply (mem_latticeCube z).mpr
  intro i
  have hpoint := F.boxAt_contains x (p + c.source.lower + data.family.origin) i
  have hwidth := (F.boxAt_width x (p + c.source.lower + data.family.origin) i).2
  have hlow := congrFun howner.2 i
  have hb : (data.template.core i : ℤ) < (base + M + h0 : ℕ) := by
    exact_mod_cast (data.template.bounds i).2.1
  have hzi := hz' i
  change (c.source.lower i + data.family.origin i ≤ z i ∧
    z i < c.source.lower i + data.family.origin i + (data.template.core i : ℤ)) at hzi
  simp only [Pi.add_apply] at hpoint
  have hnonneg : 0 ≤ z i := by omega
  rw [abs_of_nonneg hnonneg]
  push_cast
  omega

def compactCodeRegion (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (x : FreeBinaryShift 4) (p : Site 4) (code : ℕ) : Finset (Site 4) :=
  match decodeRunCandidateCoordinates R code with
  | none => ∅
  | some c => match selected c.sourcePhase c.rank x (p + c.source.lower) with
    | none => ∅
    | some data => if c.IsChosenCompactCore (some data) then relativeCompactCoreRegion c data else ∅

theorem compactCodeRegion_congr
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (codes : Finset ℕ) (catalogue : Finset (Option (WholeClassRunTuple P R M base h0 A window N)))
    (hbound : ∀ x p code, code ∈ codes → wholeClassLookupValue selected x p code ∈ catalogue)
    {x y : FreeBinaryShift 4} {p q : Site 4}
    (he : wholeClassLookupCode selected codes catalogue hbound x p = wholeClassLookupCode selected codes catalogue hbound y q)
    (code : ℕ) (hc : code ∈ codes) : compactCodeRegion selected x p code = compactCodeRegion selected y q code := by
  cases hd : decodeRunCandidateCoordinates R code with
  | none => simp only [compactCodeRegion, hd]
  | some c =>
    have hv := wholeClassLookupCode_readback selected codes catalogue hbound he code hc hd
    simp only [compactCodeRegion, hd, hv]

theorem compactCodeRegion_bound {nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (x : FreeBinaryShift 4) (p : Site 4) {code : ℕ}
    (hcode : code ∈ chosenCompactCoreRequests (reach := reach) F margin selected x p) :
    ∀ z ∈ compactCodeRegion selected x p code,
      z ∈ latticeCube 4 (3 * F.scale + (base + M + h0)) := by
  obtain ⟨hcan, c, hd, hcore⟩ := (mem_chosenCompactCoreRequests_iff F margin selected x p code).mp hcode
  cases hs : selected c.sourcePhase c.rank x (p + c.source.lower) with
  | none => simp only [hs, RunCandidateCoordinates.IsChosenCompactCore] at hcore
  | some data =>
    rw [hs] at hcore
    simp only [compactCodeRegion, hd, hs, if_pos hcore]
    exact relativeCompactCoreRegion_bound F x margin p c data hcan hd hcore

def compactCodeTarget {nearFactor gap : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap)
    (selected : WholeClassSelectorFamily P R M base h0 A window N) (negative : Bool)
    (x : FreeBinaryShift 4) (p : Site 4) (code : ℕ) (H : HalfOpenLatticeBox 4) : RectangleChargeRing P :=
  signedRunTransfer negative (normalizedRelativeRegionVector F P x p (compactCodeRegion selected x p code) H)

theorem normalized_actual_core_eq_compactCodeTarget {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (selected : WholeClassSelectorFamily P R M base h0 A window N) (negative : Bool)
    (x : FreeBinaryShift 4) (p : Site 4) (code : ℕ) (c : RunCandidateCoordinates R)
    (data : WholeClassRunTuple P R M base h0 A window N)
    (hdecode : decodeRunCandidateCoordinates R code = some c)
    (hselected : selected c.sourcePhase c.rank x (p + c.source.lower) = some data)
    (hcore : c.IsChosenCompactCore (some data)) (H : HalfOpenLatticeBox 4) :
    chargeShift P (-p) (signedRunTransfer negative
      (actualCarrierVector F x P (runGeometryCells
        (runGeometryBox (p + c.source.lower + data.family.origin) data.template.core)) (H.translate p))) =
      compactCodeTarget F selected negative x p code H := by
  simp only [compactCodeTarget, compactCodeRegion, hdecode, hselected, if_pos hcore,
    normalizedRelativeRegionVector, relativeCompactCoreRegion_atAnchor, normalizedActualCarrierVector]
  cases negative <;> simp only [signedRunTransfer, Bool.false_eq_true, if_false, if_true, map_neg]

theorem compactCodeTarget_congr {nearFactor gap reach L : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N) (negative : Bool)
    (codes : Finset ℕ) (catalogue : Finset (Option (WholeClassRunTuple P R M base h0 A window N)))
    (hbound : ∀ x p code, code ∈ codes → wholeClassLookupValue selected x p code ∈ catalogue)
    {x y : FreeBinaryShift 4} {p q : Site 4}
    (hcoarse : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (hlookup : wholeClassLookupCode selected codes catalogue hbound x p = wholeClassLookupCode selected codes catalogue hbound y q)
    (hW : 3 * F.scale + (base + M + h0) ≤ L)
    (code : ℕ) (hc : code ∈ codes)
    (hcode : code ∈ chosenCompactCoreRequests (reach := reach) F margin selected x p)
    (H : HalfOpenLatticeBox 4) :
    compactCodeTarget F selected negative x p code H = compactCodeTarget F selected negative y q code H := by
  unfold compactCodeTarget
  rw [← compactCodeRegion_congr selected codes catalogue hbound hlookup code hc]
  rw [normalizedRelativeRegionVector_congr F P hcoarse _
    (compactCodeRegion_bound F margin selected x p hcode) hW H]

def compactSourceTarget {nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N) (negative : Bool)
    (x : FreeBinaryShift 4) (p : Site 4) (H : HalfOpenLatticeBox 4) : RectangleChargeRing P :=
  ∑ code ∈ chosenCompactCoreRequests (reach := reach) F margin selected x p,
    compactCodeTarget F selected negative x p code H

theorem compactSourceTarget_congr {nearFactor gap reach L : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N) (negative : Bool)
    (codes : Finset ℕ) (catalogue : Finset (Option (WholeClassRunTuple P R M base h0 A window N)))
    (hbound : ∀ x p code, code ∈ codes → wholeClassLookupValue selected x p code ∈ catalogue)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale) (hL : reach + 12 * F.scale ≤ L)
    (hW : 3 * F.scale + (base + M + h0) ≤ L)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hcandidate : ∀ x p, actualRunCandidateCodes F R reach margin x p ⊆ codes)
    {x y : FreeBinaryShift 4} {p q : Site 4}
    (hcoarse : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (hlookup : wholeClassLookupCode selected codes catalogue hbound x p = wholeClassLookupCode selected codes catalogue hbound y q)
    (H : HalfOpenLatticeBox 4) :
    compactSourceTarget (reach := reach) F margin selected negative x p H =
      compactSourceTarget (reach := reach) F margin selected negative y q H := by
  have hfields := actual_selected_request_fields_congr selected codes catalogue hbound F margin hmesh hL
    hexcl hcandidate hcoarse hlookup
  unfold compactSourceTarget
  rw [hfields.2]
  apply Finset.sum_congr rfl
  intro code hcode
  have hc : code ∈ codes := hcandidate x p
    ((mem_chosenCompactCoreRequests_iff F margin selected x p code).mp hcode).1
  exact compactCodeTarget_congr F margin selected negative codes catalogue hbound hcoarse hlookup hW code hc hcode H

end

end ContinuousRectangleTilings
