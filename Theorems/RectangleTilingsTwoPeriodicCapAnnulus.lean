import Theorems.RectangleTilingsAnnularGrid
import Theorems.RectangleTilingsRunCapAnnulus

/-! Restore neutral cap reservations through the actual cap height.
The inner box, outer face increments, and all annular pieces have the
same two periodic transverse directions. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_positive_twoPeriodicCapAnnulus_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ, ∀ (movie : Fin 4) (start : ℤ) (height : ℕ)
      (outer inner : HalfOpenLatticeBox 3) (i j : Fin 3),
      cutoff ≤ height → i ≠ j → inner.IsNestedIn outer →
      (∀ k, (cutoff : ℤ) ≤ inner.upper k - inner.lower k) →
      (∀ k b, let z := annularGridInterval outer inner k (some b)
        z.2 - z.1 = 0 ∨ (cutoff : ℤ) ≤ z.2 - z.1) →
      (∀ k, k = i ∨ k = j → ∀ c : Option Bool, let z := annularGridInterval outer inner k c
        (M : ℤ) ∣ z.2 - z.1) →
      FiniteRegionTiling P (extrudedRegion movie start height (outer.finsetCells \ inner.finsetCells)) := by
  obtain ⟨cutoff, fill⟩ := exists_twoPeriodicBoxTiling_threshold_four hP M hM
  refine ⟨cutoff, ?_⟩
  intro movie start height outer inner i j hHeight hij hNest hWidth hGap hPeriod
  rw [← annularGridCells_cover hNest, extrudedRegion_biUnion]
  apply FiniteRegionTiling.biUnion
  · intro a ha b hb hab
    exact extrudedRegion_disjoint _ _ _ (annularGridCells_pairwiseDisjoint hNest ha hb hab)
  · intro c hc
    have hPos := ((mem_annularGridChoices outer inner c).mp hc).1
    rw [extrudedRegion_box]
    apply fill
    · intro k
      obtain rfl | ⟨l, rfl⟩ := Fin.eq_self_or_eq_succAbove movie k
      · simpa only [extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left] using
          Int.ofNat_le.mpr hHeight
      · simp only [extrudedBox_transverse_upper, extrudedBox_transverse_lower]
        have hPositive := hPos l
        change (annularGridInterval outer inner l (c l)).1 <
          (annularGridInterval outer inner l (c l)).2 at hPositive
        change (cutoff : ℤ) ≤ (annularGridInterval outer inner l (c l)).2 -
          (annularGridInterval outer inner l (c l)).1
        cases e : c l with
        | none => exact hWidth l
        | some b =>
          rw [e] at hPositive
          rcases hGap l b with hz | hw
          · omega
          · exact hw
    · refine ⟨movie.succAbove i, movie.succAbove j,
        fun he => hij (Fin.succAbove_right_injective he), ?_, ?_⟩
      · simpa only [extrudedBox_transverse_upper, extrudedBox_transverse_lower] using hPeriod i (Or.inl rfl) (c i)
      · simpa only [extrudedBox_transverse_upper, extrudedBox_transverse_lower] using hPeriod j (Or.inr rfl) (c j)

theorem TwoAxisCondition.positive_twoPeriodicCapBox_at_annulusCutoff_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (start : ℤ) (height : ℕ) (B : HalfOpenLatticeBox 3)
    (i j : Fin 3) (hij : i ≠ j) :
    let cutoff := (hP.exists_positive_twoPeriodicCapAnnulus_four M hM).choose
    cutoff ≤ height →
    (∀ k, (cutoff : ℤ) ≤ B.upper k - B.lower k) →
    (M : ℤ) ∣ B.upper i - B.lower i → (M : ℤ) ∣ B.upper j - B.lower j →
    FiniteRegionTiling P (extrudedRegion movie start height B.finsetCells) := by
  intro cutoff hHeight hFat hi hj
  obtain ⟨k, hki, hkj⟩ := (by decide : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j) i j hij
  let E := B.axisSlab k (B.lower k) (B.upper k + (cutoff : ℤ))
  let F := B.axisSlab k (B.upper k) (B.upper k + (cutoff : ℤ))
  have hK : E.lower k = B.lower k ∧ F.lower k = B.upper k ∧ E.upper k = B.upper k + (cutoff : ℤ) ∧
      F.upper k = B.upper k + (cutoff : ℤ) := by simp [E, F, HalfOpenLatticeBox.axisSlab]
  have hOther (t : Fin 3) (ht : t ≠ k) : E.lower t = B.lower t ∧ E.upper t = B.upper t ∧
      F.lower t = B.lower t ∧ F.upper t = B.upper t := by
    simp [E, F, HalfOpenLatticeBox.axisSlab, Function.update_of_ne ht]
  have hn : F.IsNestedIn E := by
    intro t
    rcases eq_or_ne t k with rfl | ht
    · rw [hK.1, hK.2.1, hK.2.2.1, hK.2.2.2]
      have hf := hFat t
      omega
    · obtain ⟨heL, heU, hfL, hfU⟩ := hOther t ht
      rw [heL, heU, hfL, hfU]
      have hf := hFat t
      omega
  have hExact : E.finsetCells \ F.finsetCells = B.finsetCells := by
    ext u
    simp only [Finset.mem_sdiff, HalfOpenLatticeBox.mem_finsetCells_iff]
    constructor
    · rintro ⟨hu, hnF⟩
      have hk := hu k
      rw [hK.1, hK.2.2.1] at hk
      have htK : u k < B.upper k := by
        by_contra h
        apply hnF
        intro t
        rcases eq_or_ne t k with rfl | ht
        · rw [hK.2.1, hK.2.2.2]
          omega
        · obtain ⟨heL, heU, hfL, hfU⟩ := hOther t ht
          rw [hfL, hfU]
          simpa only [heL, heU] using hu t
      intro t
      rcases eq_or_ne t k with rfl | ht
      · exact ⟨hk.1, htK⟩
      · simpa only [(hOther t ht).1, (hOther t ht).2.1] using hu t
    · intro hu
      constructor
      · intro t
        rcases eq_or_ne t k with rfl | ht
        · rw [hK.1, hK.2.2.1]
          have hk := hu t
          omega
        · rw [(hOther t ht).1, (hOther t ht).2.1]
          exact hu t
      · intro h
        exact (not_le_of_gt (hu k).2) (hK.2.1 ▸ (h k).1)
  rw [← hExact]
  apply (hP.exists_positive_twoPeriodicCapAnnulus_four M hM).choose_spec movie start height E F i j
    hHeight hij hn
  · intro t
    rcases eq_or_ne t k with rfl | ht
    · rw [hK.2.1, hK.2.2.2]
      omega
    · rw [(hOther t ht).2.2.1, (hOther t ht).2.2.2]
      exact hFat t
  · intro t b
    rcases eq_or_ne t k with rfl | ht
    · cases b
      · simp only [annularGridInterval, hK.1, hK.2.1]
        exact Or.inr (hFat t)
      · simp [annularGridInterval, hK.2.2.1, hK.2.2.2]
    · obtain ⟨heL, heU, hfL, hfU⟩ := hOther t ht
      cases b <;> simp [annularGridInterval, heL, heU, hfL, hfU]
  · intro t ht c
    have hne : t ≠ k := ht.elim (fun h => h.symm ▸ hki.symm) (fun h => h.symm ▸ hkj.symm)
    obtain ⟨heL, heU, hfL, hfU⟩ := hOther t hne
    cases c with
    | none =>
      simp only [annularGridInterval, hfL, hfU]
      rcases ht with rfl | rfl
      · exact hi
      · exact hj
    | some b => cases b <;> simp [annularGridInterval, heL, heU, hfL, hfU]

end ContinuousRectangleTilings
