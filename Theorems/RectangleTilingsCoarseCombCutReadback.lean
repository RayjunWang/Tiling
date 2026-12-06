import Theorems.RectangleTilingsCoarseLeadNetworkChart
import Theorems.RectangleTilingsNetworkGridPlacement

/-! Actual endpoints of the wide regular comb lie on the shared coarse atlas. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

private theorem gridPitch_endpoint_dvd (T : ℕ) (p k : ℤ) :
    (T : ℤ) ∣ p * gridPitch T + k * (T : ℤ) := by
  refine ⟨4 * p + k, ?_⟩
  unfold gridPitch
  ring

theorem placedGridRoom_meshEndpoints (T : ℕ) (p : Site 3) (j : Fin 3) :
    (T : ℤ) ∣ (placedGridRoom T p).lower j ∧ (T : ℤ) ∣ (placedGridRoom T p).upper j := by
  exact ⟨by simpa only [placedGridRoom, zero_mul, add_zero] using gridPitch_endpoint_dvd T (p j) 0,
    gridPitch_endpoint_dvd T (p j) 3⟩

theorem placedGridCore_meshEndpoints (T : ℕ) (p : Site 3) (j : Fin 3) :
    (T : ℤ) ∣ (placedGridCore T p).lower j ∧ (T : ℤ) ∣ (placedGridCore T p).upper j := by
  exact ⟨by simpa only [placedGridCore, one_mul] using gridPitch_endpoint_dvd T (p j) 1,
    gridPitch_endpoint_dvd T (p j) 2⟩

theorem RectilinearNetworkSkeleton.placedLink_meshEndpoints {V E : Type}
    (K : RectilinearNetworkSkeleton V E) (T : ℕ) (e : E) (j : Fin 3) :
    ((T : ℤ) ∣ (K.placedLink T e).lower j ∧ (T : ℤ) ∣ (K.placedLink T e).upper j) ∧
    ((T : ℤ) ∣ (K.placedLinkCore T e).lower j ∧ (T : ℤ) ∣ (K.placedLinkCore T e).upper j) := by
  by_cases hj : j = K.axis e
  · subst j
    simp only [placedLink, placedLinkCore, HalfOpenLatticeBox.axisSlab, Function.update_self]
    exact ⟨⟨(placedGridRoom_meshEndpoints T _ _).2, (placedGridRoom_meshEndpoints T _ _).1⟩,
      (placedGridRoom_meshEndpoints T _ _).2, (placedGridRoom_meshEndpoints T _ _).1⟩
  · simp only [placedLink, placedLinkCore, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
    exact ⟨placedGridRoom_meshEndpoints T _ _, placedGridCore_meshEndpoints T _ _⟩

/-- Nested regular endpoints automatically have the fat gap at a
period-aligned ambient wall. All exact wall contacts are allowed. -/
theorem HalfOpenLatticeBox.coarseAtlasCuts_of_meshEndpoints
    (B R : HalfOpenLatticeBox 3) (T fat : ℕ) (hFat : fat ≤ T) (hR : R.IsNestedIn B)
    (hAmbient : ∀ j, (T : ℤ) ∣ B.lower j ∧ (T : ℤ) ∣ B.upper j)
    (hMesh : ∀ j, (T : ℤ) ∣ R.lower j ∧ (T : ℤ) ∣ R.upper j) :
    ∀ j, IsCoarseAtlasCut B B.lower T fat j (R.lower j) ∧
      IsCoarseAtlasCut B B.lower T fat j (R.upper j) := by
  intro j
  have mk (x : ℤ) (h : (T : ℤ) ∣ x) (hlo : B.lower j ≤ x) (hhi : x ≤ B.upper j) :
      IsCoarseAtlasCut B B.lower T fat j x := by
    by_cases hl : x = B.lower j
    · exact Or.inl hl
    by_cases hu : x = B.upper j
    · exact Or.inr (Or.inl hu)
    have hf := Int.ofNat_le.mpr hFat
    have hdiff := dvd_sub h (hAmbient j).1
    have hup := dvd_sub (hAmbient j).2 h
    have hLower := Int.le_of_dvd (show 0 < x - B.lower j by omega) hdiff
    have hUpper := Int.le_of_dvd (show 0 < B.upper j - x by omega) hup
    exact Or.inr (Or.inr ⟨Int.modEq_iff_dvd.mpr (by simpa only [neg_sub] using hdiff.neg_right), by omega, by omega⟩)
  have h := hR j
  exact ⟨mk _ (hMesh j).1 h.1 (h.2.1.trans h.2.2), mk _ (hMesh j).2 (h.1.trans h.2.1) h.2.2⟩

end ContinuousRectangleTilings
