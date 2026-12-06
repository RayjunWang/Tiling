import Theorems.RectangleTilingsWholeClassLocalCodes

/-!
# Actual source request fields agree under the complete finite key

The actual coarse chart determines the candidate labels. The retained
whole-class lookup values determine compact-core and nonzero-edge tests.
Their conjunction therefore transports both actual request fields exactly.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

section

variable {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (selected : WholeClassSelectorFamily P R M base h0 A window N) (codes : Finset ℕ)
    (catalogue : Finset (Option (WholeClassRunTuple P R M base h0 A window N)))
    (hbound : ∀ x p code, code ∈ codes → wholeClassLookupValue selected x p code ∈ catalogue)

theorem wholeClassLookupCode_active_test_congr {x y : FreeBinaryShift 4} {p q : Site 4}
    (he : wholeClassLookupCode selected codes catalogue hbound x p = wholeClassLookupCode selected codes catalogue hbound y q)
    (code : ℕ) (hc : code ∈ codes) :
    chosenActiveRunTest selected x p code = chosenActiveRunTest selected y q code := by
  cases hd : decodeRunCandidateCoordinates R code with
  | none => simp only [chosenActiveRunTest, hd]
  | some c =>
    have hv := wholeClassLookupCode_readback selected codes catalogue hbound he code hc hd
    simp only [chosenActiveRunTest, hd, hv]

theorem wholeClassLookupCode_compact_test_congr {x y : FreeBinaryShift 4} {p q : Site 4}
    (he : wholeClassLookupCode selected codes catalogue hbound x p = wholeClassLookupCode selected codes catalogue hbound y q)
    (code : ℕ) (hc : code ∈ codes) :
    chosenCompactCoreTest selected x p code = chosenCompactCoreTest selected y q code := by
  cases hd : decodeRunCandidateCoordinates R code with
  | none => simp only [chosenCompactCoreTest, hd]
  | some c =>
    have hv := wholeClassLookupCode_readback selected codes catalogue hbound he code hc hd
    simp only [chosenCompactCoreTest, hd, hv]

theorem actual_selected_request_fields_congr
    {nearFactor gap reach L : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale) (hL : reach + 12 * F.scale ≤ L)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hcandidate : ∀ x p, actualRunCandidateCodes F R reach margin x p ⊆ codes)
    {x y : FreeBinaryShift 4} {p q : Site 4}
    (hcoarse : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (hlookup : wholeClassLookupCode selected codes catalogue hbound x p = wholeClassLookupCode selected codes catalogue hbound y q) :
    chosenActiveRunRequests (reach := reach) F margin selected y q = chosenActiveRunRequests (reach := reach) F margin selected x p ∧
      chosenCompactCoreRequests (reach := reach) F margin selected y q = chosenCompactCoreRequests (reach := reach) F margin selected x p := by
  have hc := actualRunCandidateCodes_congr_of_normalized_code F hcoarse R margin hmesh hL (hexcl x) (hexcl y)
  constructor
  · unfold chosenActiveRunRequests
    rw [hc]
    apply Finset.filter_congr
    intro code hcode
    rw [wholeClassLookupCode_active_test_congr selected codes catalogue hbound hlookup code (hcandidate x p hcode)]
  · unfold chosenCompactCoreRequests
    rw [hc]
    apply Finset.filter_congr
    intro code hcode
    rw [wholeClassLookupCode_compact_test_congr selected codes catalogue hbound hlookup code (hcandidate x p hcode)]

end

end ContinuousRectangleTilings
