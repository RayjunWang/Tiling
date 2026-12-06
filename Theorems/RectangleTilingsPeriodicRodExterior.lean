import Theorems.RectangleTilingsProjectedRodExterior

/-!
# Positive exteriors from actual common-phase endpoint geometry

The cut list is constructed from the literal boxes. Its cardinality is
bounded by the obstacle count; its fat spacing follows from the actual
common endpoint phase. No spacing assertion is inferred from disjointness.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedRodExterior

def endpointLevels {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3)
    (R : ι → HalfOpenLatticeBox 3) (j : Fin 3) : Finset ℤ :=
  insert (B.lower j) (insert (B.upper j) ((I.image (fun i => (R i).lower j)) ∪ I.image (fun i => (R i).upper j)))

theorem endpointLevels_card {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3)
    (R : ι → HalfOpenLatticeBox 3) (j : Fin 3) : (endpointLevels I B R j).card ≤ 2 * I.card + 2 := by
  classical
  have h0 := Finset.card_insert_le (B.lower j)
    (insert (B.upper j) ((I.image (fun i => (R i).lower j)) ∪ I.image (fun i => (R i).upper j)))
  have h1 := Finset.card_insert_le (B.upper j) ((I.image (fun i => (R i).lower j)) ∪ I.image (fun i => (R i).upper j))
  have h2 := Finset.card_union_le (I.image (fun i => (R i).lower j)) (I.image (fun i => (R i).upper j))
  have h3 : (I.image (fun i => (R i).lower j)).card ≤ I.card := Finset.card_image_le
  have h4 : (I.image (fun i => (R i).upper j)).card ≤ I.card := Finset.card_image_le
  change (insert (B.lower j) (insert (B.upper j) ((I.image (fun i => (R i).lower j)) ∪ I.image (fun i => (R i).upper j)))).card ≤ _
  omega

theorem endpointLevels_phase {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3)
    (R : ι → HalfOpenLatticeBox 3) (period : ℕ)
    (hB : ∀ j, (period : ℤ) ∣ B.upper j - B.lower j)
    (hR : ∀ i ∈ I, ∀ j, (period : ℤ) ∣ (R i).lower j - B.lower j ∧
      (period : ℤ) ∣ (R i).upper j - B.lower j) :
    ∀ j x, x ∈ endpointLevels I B R j → Int.ModEq (period : ℤ) x (B.lower j) := by
  intro j x hx
  simp only [endpointLevels, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
  rcases hx with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact Int.ModEq.refl _
  · exact (Int.modEq_iff_dvd.mpr (hB j)).symm
  · exact (Int.modEq_iff_dvd.mpr (hR i hi j).1).symm
  · exact (Int.modEq_iff_dvd.mpr (hR i hi j).2).symm

theorem endpointLevels_gap {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3)
    (R : ι → HalfOpenLatticeBox 3) (period fat : ℕ) (hFat : fat ≤ period)
    (hB : ∀ j, (period : ℤ) ∣ B.upper j - B.lower j)
    (hR : ∀ i ∈ I, ∀ j, (period : ℤ) ∣ (R i).lower j - B.lower j ∧
      (period : ℤ) ∣ (R i).upper j - B.lower j) :
    ∀ j x y, x ∈ endpointLevels I B R j → y ∈ endpointLevels I B R j → x < y → (fat : ℤ) ≤ y - x := by
  intro j x y hx hy hxy
  have hpx := endpointLevels_phase I B R period hB hR j x hx
  have hpy := endpointLevels_phase I B R period hB hR j y hy
  have hd := Int.modEq_iff_dvd.mp (hpx.trans hpy.symm)
  exact (Int.ofNat_le.mpr hFat).trans (Int.le_of_dvd (sub_pos.mpr hxy) hd)

end ContinuousRectangleTilings.ProjectedRodExterior

namespace ContinuousRectangleTilings

/-- Positive filling around actual separated periodic rods, with fat
endpoint geometry derived from their common phase. The threshold is
chosen before the period, lengths, and literal endpoint positions. -/
theorem TwoAxisCondition.exists_positiveSeparatedRodExterior_periodic_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) (N : ℕ) :
    ∃ threshold : ℕ, 0 < threshold ∧ ∀ {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3)
      (R : ι → HalfOpenLatticeBox 3) (period : ℕ), threshold ≤ period → I.card ≤ N →
      (∀ i ∈ I, (R i).IsNestedIn B) →
      (∀ i ∈ I, ∀ j, (R i).lower j < (R i).upper j) →
      (∀ i ∈ I, ProjectedRodExterior.NonspanningTwo B (R i)) →
      ((I : Set ι).Pairwise fun i j => (R i).SeparatedBy (R j) 1) →
      (∀ j, (period : ℤ) ∣ B.upper j - B.lower j) →
      (∀ i ∈ I, ∀ j, (period : ℤ) ∣ (R i).lower j - B.lower j ∧
        (period : ℤ) ∣ (R i).upper j - B.lower j) →
      finiteRegionCharge P (cohortCommonExterior B I R) = 0 →
      FiniteRegionTiling P (cohortCommonExterior B I R) := by
  obtain ⟨fat, hFat, hFill⟩ := hP.exists_positiveSeparatedRodExterior_of_endpointGrid_three (2 * N + 2)
  refine ⟨fat, hFat, ?_⟩
  intro ι I B R period hPeriod hCount hNest hPos hNonspan hSep hB hR hZero
  apply hFill I B R (ProjectedRodExterior.endpointLevels I B R) hNest hPos hNonspan hSep
  · intro j
    exact (ProjectedRodExterior.endpointLevels_card I B R j).trans (by omega)
  · intro j
    simp [ProjectedRodExterior.endpointLevels]
  · intro i hi j
    simp only [ProjectedRodExterior.endpointLevels, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    exact ⟨Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)), Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩))⟩
  · exact ProjectedRodExterior.endpointLevels_gap I B R period fat hPeriod hB hR
  · exact hZero

end ContinuousRectangleTilings
