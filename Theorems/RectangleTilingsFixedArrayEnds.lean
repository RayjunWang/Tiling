import Theorems.RectangleTilingsLiteralArrayTracks

/-! Retain the exact event and cap anchors while placing internal tracks. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

theorem ArrayTrack.birthRow_eq_zero_iff (M : ℕ+) (p : ArrayTrack P) :
    p.birthRow M = 0 ↔ p.kind = .input := by
  by_cases h : p.kind = .input <;> simp [birthRow, h]

theorem ArrayTrack.deathColumn_eq_zero_iff (M : ℕ+) (i : Fin 4) (p : ArrayTrack P) :
    p.deathColumn M i = 0 ↔ p.kind = .output := by
  by_cases h : p.kind = .output <;> simp [deathColumn, h]

/-- Footprints inside different grid strips have at least the requested
separation, even when the strips share a face. -/
theorem arrayGridStrip_separated_inside (B : HalfOpenLatticeBox 3) (axis : Fin 3) (width s t gap : ℕ)
    (hne : s ≠ t) (A C : HalfOpenLatticeBox 3)
    (hA : (arrayGridStrip B axis width s).lower axis + (gap : ℤ) ≤ A.lower axis ∧
      A.upper axis + (gap : ℤ) ≤ (arrayGridStrip B axis width s).upper axis)
    (hC : (arrayGridStrip B axis width t).lower axis + (gap : ℤ) ≤ C.lower axis ∧
      C.upper axis + (gap : ℤ) ≤ (arrayGridStrip B axis width t).upper axis) :
    A.SeparatedBy C (gap : ℤ) := by
  have hs (p q : ℕ) (h : p < q) :
      (arrayGridStrip B axis width p).upper axis ≤ (arrayGridStrip B axis width q).lower axis := by
    rw [arrayGridStrip_upper, arrayGridStrip_lower]
    have hn : (p : ℤ) + 1 ≤ (q : ℤ) := by omega
    have hm := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg width)
    omega
  have hG := Int.natCast_nonneg gap
  rcases lt_or_gt_of_ne hne with h | h
  · have hz := hs s t h
    exact ⟨axis, Or.inl (by omega)⟩
  · have hz := hs t s h
    exact ⟨axis, Or.inr (by omega)⟩

/-- The terminal rows and columns keep their actual preassigned anchors.
Interior tracks may move by periods into their free grid cells. -/
theorem exists_arrayTrackPlacement_with_fixed_ends (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (n scale g width : ℕ) (ha : Nat.ModEq (M : ℕ) scale 1)
    (B : HalfOpenLatticeBox 3) (t : Fin n → ArrayTrack P)
    (hWide : footprintPackingWidth (M : ℕ) scale g n ≤ width)
    (hDepth : (footprintPackingWidth (M : ℕ) scale g n : ℤ) ≤ B.upper 2 - B.lower 2)
    (hRows : (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ) ≤ B.upper 0 - B.lower 0)
    (hCols : (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ) ≤ B.upper 1 - B.lower 1) :
    let fixed := fun j => (t j).kind = .input ∨ (t j).kind = .output
    let row := fun j => arrayGridStrip B 0 width ((t j).birthRow M).val
    let col := fun j => arrayGridStrip B 1 width ((t j).deathColumn M i).val
    let fits := fun j (a : Atom P) => ∀ k G, (G = row j ∨ G = col j) →
      (G : HalfOpenLatticeBox 3).lower k + (g : ℤ) ≤ (arrayFootprint i a scale).lower k ∧
        (arrayFootprint i a scale).upper k + (g : ℤ) ≤ G.upper k
    (∀ j, fixed j → fits j (t j).source) →
    (∀ j k, j ≠ k → fixed j → fixed k →
      (arrayFootprint i (t j).source scale).SeparatedBy (arrayFootprint i (t k).source scale) (g : ℤ)) →
    ∃ placed : Fin n → Atom P,
      (∀ j, fixed j → placed j = (t j).source) ∧
      (∀ j, (placed j).tile = (t j).source.tile ∧ (placed j).height = (t j).source.height ∧
        ∀ k, (placed j).anchor k ≡ (t j).source.anchor k [ZMOD (M : ℤ)]) ∧
      (∀ j, fits j (placed j)) ∧
      Pairwise (fun j k => (arrayFootprint i (placed j) scale).SeparatedBy
        (arrayFootprint i (placed k) scale) (g : ℤ)) := by
  classical
  intro fixed row col fits hFixed hFixedSep
  obtain ⟨free, hFree, hFitFree, hSepFree⟩ := exists_arrayGridPlacement M i hM n scale g _ _ width ha
    B (fun j => (t j).source) (fun j => (t j).birthRow M) (fun j => (t j).deathColumn M i)
    hWide hDepth hRows hCols
  let placed (j : Fin n) := if fixed j then (t j).source else free j
  have hfit (j : Fin n) : fits j (placed j) := by
    by_cases h : fixed j
    · simpa [placed, h] using hFixed j h
    · simpa only [placed, if_neg h] using hFitFree j
  have mixed (j k : Fin n) (hj : fixed j) (hk : ¬fixed k) :
      (arrayFootprint i (placed j) scale).SeparatedBy (arrayFootprint i (placed k) scale) (g : ℤ) := by
    rcases hj with hJ | hJ
    · have hNe : ((t j).birthRow M).val ≠ ((t k).birthRow M).val := by
        intro he
        have hj0 := ((t j).birthRow_eq_zero_iff M).mpr hJ
        have hk0 := (Fin.ext he).symm.trans hj0
        exact hk (Or.inl (((t k).birthRow_eq_zero_iff M).mp hk0))
      exact arrayGridStrip_separated_inside B 0 width _ _ g hNe _ _
        (hfit j 0 (row j) (Or.inl rfl)) (hfit k 0 (row k) (Or.inl rfl))
    · have hNe : ((t j).deathColumn M i).val ≠ ((t k).deathColumn M i).val := by
        intro he
        have hj0 := ((t j).deathColumn_eq_zero_iff M i).mpr hJ
        have hk0 := (Fin.ext he).symm.trans hj0
        exact hk (Or.inr (((t k).deathColumn_eq_zero_iff M i).mp hk0))
      exact arrayGridStrip_separated_inside B 1 width _ _ g hNe _ _
        (hfit j 1 (col j) (Or.inr rfl)) (hfit k 1 (col k) (Or.inr rfl))
  refine ⟨placed, fun j hj => if_pos hj, ?_, hfit, ?_⟩
  · intro j
    by_cases h : fixed j
    · simp [placed, h, Int.ModEq.refl]
    · simpa [placed, h] using hFree j
  · intro j k hne
    by_cases hj : fixed j <;> by_cases hk : fixed k
    · simpa [placed, hj, hk] using hFixedSep j k hne hj hk
    · exact mixed j k hj hk
    · obtain ⟨axis, h⟩ := mixed k j hk hj
      exact ⟨axis, h.symm⟩
    · simpa [placed, hj, hk] using hSepFree hne

end ContinuousRectangleTilings.ProjectedArray

