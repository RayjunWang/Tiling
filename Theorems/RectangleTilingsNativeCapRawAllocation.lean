import Theorems.RectangleTilingsNativeCapRawGeometry

/-! Actual shared cap enclosure placement from raw physical margins.
Callers do not choose the enclosures, endpoint levels or outlet corners. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_capLateEnclosures_of_raw_expansion {d : ℕ} {ι : Type}
    (mesh coarse side guard : ℕ) (hMesh : 0 < mesh) (hCoarse : 0 < coarse)
    (hDiv : mesh ∣ coarse) (hSide : 2 * (side + guard) ≤ coarse)
    (B : HalfOpenLatticeBox d) (I active : Finset ι) (P H : ι → HalfOpenLatticeBox d) (hActive : active ⊆ I)
    (bound : ℕ) (expansion clear : ℤ)
    (hB : ∀ j, (coarse : ℤ) ≤ B.upper j - B.lower j)
    (hH : ∀ i ∈ I, (H i).IsNestedIn B)
    (hPNest : ∀ i ∈ I, (P i).IsNestedIn (H i))
    (hExpansion : ∀ i ∈ I, ∀ j,
      (P i).lower j - (H i).lower j ≤ expansion ∧ (H i).upper j - (P i).upper j ≤ expansion)
    (hBound : ∀ i ∈ active, ∀ j, (P i).upper j - (P i).lower j ≤ (bound : ℤ))
    (hRoom : ∀ j, (bound : ℤ) + 2 * expansion < B.upper j - B.lower j)
    (hRawLower : ∀ i ∈ I, ∀ j, (P i).lower j = B.lower j ∨
      (coarse : ℤ) + expansion ≤ (P i).lower j - B.lower j)
    (hRawUpper : ∀ i ∈ I, ∀ j, (P i).upper j = B.upper j ∨
      (coarse : ℤ) + expansion ≤ B.upper j - (P i).upper j)
    (hRawPair : (I : Set ι).Pairwise fun i k => (P i).SeparatedBy (P k)
      (2 * expansion + 6 * (coarse : ℤ) + clear)) :
    ∃ (E : ι → HalfOpenLatticeBox d) (levels : Fin d → Finset ℤ),
      (∀ i ∈ I, (H i).IsNestedIn (E i) ∧ (E i).IsNestedIn B) ∧
      (∀ i ∈ I, HasRegularEndpoints B mesh (E i) ∧ HasRegularEndpoints B coarse (E i)) ∧
      (∀ i ∈ active, ∀ j, (H i).upper j - (H i).lower j + 2 * ((side + guard : ℕ) : ℤ) ≤ (E i).upper j - (E i).lower j) ∧
      (∀ j, (levels j).card ≤ 2 * I.card + 2 ∧ B.lower j ∈ levels j ∧ B.upper j ∈ levels j) ∧
      (∀ i ∈ I, ∀ j, (E i).lower j ∈ levels j ∧ (E i).upper j ∈ levels j) ∧
      (∀ j x z, x ∈ levels j → z ∈ levels j → x < z → (coarse : ℤ) ≤ z - x) ∧
      (∀ i ∈ I, ∀ j, (E i).upper j - (H i).upper j ≤ 3 * (coarse : ℤ) ∧
        (H i).lower j - (E i).lower j ≤ 3 * (coarse : ℤ)) ∧
      ((I : Set ι).Pairwise fun i k => (E i).SeparatedBy (E k) clear) ∧
      (∀ i ∈ I, ∀ (W : HalfOpenLatticeBox d) (gap : ℤ),
        (H i).SeparatedBy W (3 * (coarse : ℤ) + gap) → (E i).SeparatedBy W gap) ∧
      ∃ corner : ι → Fin d → Bool, ∀ i ∈ active, ∀ j,
        if corner i j then (E i).lower j + ((side + guard : ℕ) : ℤ) ≤ (H i).lower j
        else (H i).upper j + ((side + guard : ℕ) : ℤ) ≤ (E i).upper j := by
  obtain ⟨hNonspan, hLower, hUpper, hPair⟩ :=
    capHalo_geometry_of_raw_expansion B I active P H hActive coarse bound expansion clear
      hH hPNest hExpansion hBound hRoom hRawLower hRawUpper hRawPair
  exact exists_markedNativeCapLateEnclosures mesh coarse side guard hMesh hCoarse hDiv hSide
    B I active H hActive clear hB hH hNonspan hLower hUpper hPair

end ContinuousRectangleTilings

