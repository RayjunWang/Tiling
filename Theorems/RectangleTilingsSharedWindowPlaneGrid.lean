import Theorems.RectangleTilingsTwoWindowGridPhase

/-! The actual finite common grid contains the two literal walls and
all fixed-phase lines at distance at least one mesh from them. It is
available before any rib is rounded and also when there are no ribs. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

def wallTrimmedGridCuts (lo hi phase : ℤ) (mesh : ℕ) : Finset ℤ :=
  insert lo (insert hi ((Finset.Icc (lo + (mesh : ℤ)) (hi - (mesh : ℤ))).filter
    fun q => q ≡ phase [ZMOD (mesh : ℤ)]))

theorem wallTrimmedGridCuts_walls (lo hi phase : ℤ) (mesh : ℕ) :
    lo ∈ wallTrimmedGridCuts lo hi phase mesh ∧ hi ∈ wallTrimmedGridCuts lo hi phase mesh :=
  ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩

theorem wallTrimmedGridCuts_gap (lo hi phase : ℤ) (mesh : ℕ) (hSpan : (mesh : ℤ) ≤ hi - lo) :
    ∀ x y, x ∈ wallTrimmedGridCuts lo hi phase mesh → y ∈ wallTrimmedGridCuts lo hi phase mesh →
      x < y → (mesh : ℤ) ≤ y - x := by
  apply fixedGridWallCuts_gap mesh lo hi phase _ hSpan
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Or.inl rfl
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Or.inr (Or.inl rfl)
  obtain ⟨hBounds, hPhase⟩ := Finset.mem_filter.mp hx
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hBounds
  exact Or.inr (Or.inr ⟨hl, by omega, hPhase⟩)

theorem wallTrimmedGridCuts_avoidWindow (lo hi phase : ℤ) (mesh depth : ℕ)
    (a b : ℤ) (hLower : lo + (depth : ℤ) ≤ a) (hUpper : b + (depth : ℤ) ≤ hi)
    (hLines : ∀ k : ℤ, phase + k * (mesh : ℤ) ≤ a - (depth : ℤ) ∨
      b + (depth : ℤ) ≤ phase + k * (mesh : ℤ)) :
    ∀ q ∈ wallTrimmedGridCuts lo hi phase mesh,
      q ≤ a - (depth : ℤ) ∨ b + (depth : ℤ) ≤ q := by
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact Or.inl (by omega)
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact Or.inr hUpper
  have hp := (Finset.mem_filter.mp hq).2
  have hd : (mesh : ℤ) ∣ q - phase := Int.modEq_iff_dvd.mp hp.symm
  obtain ⟨k, hk⟩ := hd
  have he : q = phase + k * (mesh : ℤ) := by rw [mul_comm] at hk; omega
  rw [he]
  exact hLines k

theorem exists_sharedWindowPlaneGrid (period mesh bound depth : ℕ) (hPeriod : 0 < period)
    (hMesh : twoWindowGridPhaseWidth period bound depth ≤ mesh)
    (B : HalfOpenLatticeBox 2) (window : Bool → HalfOpenLatticeBox 2) (residue : Site 2)
    (hSpan : ∀ j, (mesh : ℤ) ≤ B.upper j - B.lower j)
    (hWidth : ∀ w j, (window w).upper j - (window w).lower j ≤ (bound : ℤ))
    (hWalls : ∀ w j, B.lower j + (depth : ℤ) ≤ (window w).lower j ∧
      (window w).upper j + (depth : ℤ) ≤ B.upper j) :
    ∃ phase : Site 2, (∀ j, 0 ≤ phase j ∧ phase j < (mesh : ℤ) ∧
      phase j ≡ residue j [ZMOD (period : ℤ)]) ∧
    let levels := fun j => wallTrimmedGridCuts (B.lower j) (B.upper j) (phase j) mesh
    (∀ j, B.lower j ∈ levels j ∧ B.upper j ∈ levels j) ∧
    (∀ j x y, x ∈ levels j → y ∈ levels j → x < y → (mesh : ℤ) ≤ y - x) ∧
    ∀ w j q, q ∈ levels j → q ≤ (window w).lower j - (depth : ℤ) ∨
      (window w).upper j + (depth : ℤ) ≤ q := by
  obtain ⟨phase, hPhase, hLines⟩ := exists_twoWindowPlaneGridPhase period mesh bound depth hPeriod hMesh window residue hWidth
  refine ⟨phase, hPhase, ?_⟩
  intro levels
  refine ⟨fun j => wallTrimmedGridCuts_walls _ _ _ _, fun j => wallTrimmedGridCuts_gap _ _ _ _ (hSpan j), ?_⟩
  intro w j
  exact wallTrimmedGridCuts_avoidWindow _ _ _ _ depth _ _ (hWalls w j).1 (hWalls w j).2 (hLines w j)

end ContinuousRectangleTilings
