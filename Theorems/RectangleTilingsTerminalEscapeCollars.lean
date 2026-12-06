import Theorems.RectangleTilingsTerminalEscapeExterior
import Theorems.RectangleTilingsCohortCommonExterior

/-!
# Actual clipped collars of bounded terminal escapes

The source room may meet the ambient boundary. Expanding its bounded
escape hull by one lattice unit, and clipping at that boundary, produces
a connected exposed collar. This gives finite-family exterior paths
without requiring any clearance from columns that will be removed later.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapes

def clippedNeighborhood (B T : HalfOpenLatticeBox 2) (radius : ℤ) : HalfOpenLatticeBox 2 :=
  ⟨fun j => max (B.lower j) (T.lower j - radius - 1),
    fun j => min (B.upper j) (T.upper j + radius + 1)⟩

theorem clippedNeighborhood_nested (B T : HalfOpenLatticeBox 2) (radius : ℤ)
    (hR : 0 ≤ radius) (hT : T.IsNestedIn B) :
    T.IsNestedIn (clippedNeighborhood B T radius) ∧
      (clippedNeighborhood B T radius).IsNestedIn B := by
  have hl (j : Fin 2) : (clippedNeighborhood B T radius).lower j ≤ T.lower j :=
    max_le (hT j).1 (by omega)
  have hu (j : Fin 2) : T.upper j ≤ (clippedNeighborhood B T radius).upper j :=
    le_min (hT j).2.2 (by omega)
  exact ⟨fun j => ⟨hl j, (hT j).2.1, hu j⟩,
    fun j => ⟨le_max_left _ _, (hl j).trans ((hT j).2.1.trans (hu j)), min_le_left _ _⟩⟩

theorem neighborhood_hull_gaps (a : ℕ) (T B : HalfOpenLatticeBox 2) (q : Site 2)
    (y D R : ℤ) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQ : ∀ j, |q j - T.lower j| ≤ D) (hy : |y - T.lower 1| ≤ R)
    (hRoom : ∀ j, T.upper j - T.lower j + 2 * (D + R) < B.upper j - B.lower j) :
    ∀ j, (clippedNeighborhood B T (D + R)).lower j < (hull a T q y).lower j ∨
      (hull a T q y).upper j < (clippedNeighborhood B T (D + R)).upper j := by
  intro j
  have hb := hull_local_bound a T q y D R hD hR hFat hQ hy j
  have hg : B.lower j < (hull a T q y).lower j ∨ (hull a T q y).upper j < B.upper j := by
    have hr := hRoom j
    omega
  rcases hg with h | h
  · exact Or.inl (max_lt h (by omega))
  · exact Or.inr (lt_min h (by omega))

theorem neighborhood_exterior_connected (a : ℕ) (ha : 0 < a)
    (T B : HalfOpenLatticeBox 2) (q : Site 2) (y D R : ℤ)
    (hT : T.IsNestedIn B) (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQInside : ∀ j, B.lower j < q j ∧ q j + (a : ℤ) < B.upper j)
    (hyInside : B.lower 1 ≤ y ∧ y + (a : ℤ) ≤ B.upper 1)
    (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hQ : ∀ j, |q j - T.lower j| ≤ D) (hy : |y - T.lower 1| ≤ R)
    (hRoom : ∀ j, T.upper j - T.lower j + 2 * (D + R) < B.upper j - B.lower j) :
    RegionPathConnected LatticeUnitAdjacent
      ((clippedNeighborhood B T (D + R)).cells \ (cells a T q y : Set (Site 2))) := by
  let E := clippedNeighborhood B T (D + R)
  have hNest := (clippedNeighborhood_nested B T (D + R) (by omega) hT).1
  have hQ' (j : Fin 2) : E.lower j < q j ∧ q j + (a : ℤ) < E.upper j := by
    have hq := abs_le.mp (hQ j)
    have hf := hFat j
    exact ⟨max_lt (hQInside j).1 (by omega), lt_min (hQInside j).2 (by omega)⟩
  have hy' : E.lower 1 ≤ y ∧ y + (a : ℤ) ≤ E.upper 1 := by
    have hh := abs_le.mp hy
    have hf := hFat 1
    exact ⟨max_le hyInside.1 (by omega), le_min hyInside.2 (by omega)⟩
  have hGaps := neighborhood_hull_gaps a T B q y D R hD hR hFat hQ hy hRoom
  intro u v hu hv
  have hp := exterior_unit_connected a ha T E q y hNest hFat hQ' hy' hGaps u v
    (Finset.mem_sdiff.mpr ⟨(E.mem_finsetCells_iff _).mpr hu.1, hu.2⟩)
    (Finset.mem_sdiff.mpr ⟨(E.mem_finsetCells_iff _).mpr hv.1, hv.2⟩)
  apply Relation.ReflTransGen.mono ?_ hp
  intro x z h
  have hx := Finset.mem_sdiff.mp h.1
  have hz := Finset.mem_sdiff.mp h.2.1
  exact ⟨⟨(E.mem_finsetCells_iff _).mp hx.1, hx.2⟩,
    ⟨(E.mem_finsetCells_iff _).mp hz.1, hz.2⟩, h.2.2⟩

theorem neighborhood_exterior_nonempty (a : ℕ) (ha : 0 < a)
    (T B : HalfOpenLatticeBox 2) (q : Site 2) (y D R : ℤ)
    (hT : T.IsNestedIn B) (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQInside : ∀ j, B.lower j < q j ∧ q j + (a : ℤ) < B.upper j)
    (hyInside : B.lower 1 ≤ y ∧ y + (a : ℤ) ≤ B.upper 1)
    (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hQ : ∀ j, |q j - T.lower j| ≤ D) (hy : |y - T.lower 1| ≤ R)
    (hRoom : ∀ j, T.upper j - T.lower j + 2 * (D + R) < B.upper j - B.lower j) :
    ((clippedNeighborhood B T (D + R)).cells \ (cells a T q y : Set (Site 2))).Nonempty := by
  let E := clippedNeighborhood B T (D + R)
  let A := hull a T q y
  have ha' : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  have hNest := hull_nested a T B q y ha hT (fun j => ⟨(hQInside j).1.le, (hQInside j).2.le⟩) hyInside
  have hBounds := hull_local_bound a T q y D R hD hR hFat hQ hy
  have hAE (j : Fin 2) : E.lower j ≤ A.lower j ∧ A.upper j ≤ E.upper j := by
    change max (B.lower j) (T.lower j - (D + R) - 1) ≤ (hull a T q y).lower j ∧
      (hull a T q y).upper j ≤ min (B.upper j) (T.upper j + (D + R) + 1)
    have hb := hBounds j
    exact ⟨max_le (hNest j).1 (by omega), le_min (hNest j).2.2 (by omega)⟩
  have hPos (j : Fin 2) : A.lower j < A.upper j := by
    have hp : T.lower ∈ T.finsetCells := by
      rw [HalfOpenLatticeBox.mem_finsetCells_iff]
      intro k
      have hf := hFat k
      exact ⟨le_rfl, by omega⟩
    exact ((A.mem_finsetCells_iff _).mp
      (hull_contains a T q y (piece_subset_cells a T q y 0 (source_mem a T y hp))) j).1.trans_lt
        (((A.mem_finsetCells_iff _).mp
      (hull_contains a T q y (piece_subset_cells a T q y 0 (source_mem a T y hp))) j).2)
  rcases neighborhood_hull_gaps a T B q y D R hD hR hFat hQ hy hRoom 0 with h | h
  · let u := Function.update A.lower 0 (E.lower 0)
    refine ⟨u, ?_, ?_⟩
    · intro j
      by_cases hj : j = 0
      · subst j
        simpa only [u, Function.update_self] using
          And.intro (le_refl (E.lower 0)) (h.trans ((hPos 0).trans_le (hAE 0).2))
      · simpa only [u, Function.update_of_ne hj] using
          And.intro (hAE j).1 ((hPos j).trans_le (hAE j).2)
    · intro hu
      have hh := (((A.mem_finsetCells_iff _).mp (hull_contains a T q y hu)) 0).1
      simp only [u, Function.update_self] at hh
      exact (not_le_of_gt h) hh
  · let u := Function.update A.lower 0 (A.upper 0)
    refine ⟨u, ?_, ?_⟩
    · intro j
      by_cases hj : j = 0
      · subst j
        simpa only [u, Function.update_self] using
          And.intro ((hAE 0).1.trans (hPos 0).le) h
      · simpa only [u, Function.update_of_ne hj] using
          And.intro (hAE j).1 ((hPos j).trans_le (hAE j).2)
    · intro hu
      have hh := (((A.mem_finsetCells_iff _).mp (hull_contains a T q y hu)) 0).2
      simp only [u, Function.update_self] at hh
      exact (lt_irrefl _) hh

theorem neighborhood_exposed_frontier (a : ℕ) (T B : HalfOpenLatticeBox 2)
    (q : Site 2) (y D R : ℤ) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQ : ∀ j, |q j - T.lower j| ≤ D) (hy : |y - T.lower 1| ≤ R)
    {u v : Site 2} (hu : u ∈ B.cells \ (cells a T q y : Set (Site 2)))
    (hv : v ∈ cells a T q y) (hUV : LatticeUnitAdjacent u v) :
    u ∈ (clippedNeighborhood B T (D + R)).cells \ (cells a T q y : Set (Site 2)) := by
  refine ⟨?_, hu.2⟩
  have hvH := ((hull a T q y).mem_finsetCells_iff _).mp (hull_contains a T q y hv)
  obtain ⟨axis, hs, he⟩ := hUV
  intro j
  have hb := hull_local_bound a T q y D R hD hR hFat hQ hy j
  have hvj := hvH j
  have hd : T.lower j - (D + R) - 1 ≤ u j ∧ u j < T.upper j + (D + R) + 1 := by
    by_cases hj : j = axis
    · subst j
      rcases hs with hs | hs <;> omega
    · rw [he j hj]
      omega
  exact ⟨max_le (hu.1 j).1 hd.1, lt_min (hu.1 j).2 hd.2⟩

/-- Complete finite-family exterior connectivity, with all collars
derived from the actual bounded escape geometry and source separation. -/
theorem separated_escapes_exterior_connected {ι : Type} (I : Finset ι)
    (a : ℕ) (ha : 0 < a) (B : HalfOpenLatticeBox 2) (T : ι → HalfOpenLatticeBox 2)
    (q : ι → Site 2) (y : ι → ℤ) (D R : ℤ)
    (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hT : ∀ i ∈ I, (T i).IsNestedIn B)
    (hFat : ∀ i ∈ I, ∀ j, (a : ℤ) ≤ (T i).upper j - (T i).lower j)
    (hQInside : ∀ i ∈ I, ∀ j, B.lower j < q i j ∧ q i j + (a : ℤ) < B.upper j)
    (hyInside : ∀ i ∈ I, B.lower 1 ≤ y i ∧ y i + (a : ℤ) ≤ B.upper 1)
    (hQ : ∀ i ∈ I, ∀ j, |q i j - (T i).lower j| ≤ D)
    (hy : ∀ i ∈ I, |y i - (T i).lower 1| ≤ R)
    (hRoom : ∀ i ∈ I, ∀ j, (T i).upper j - (T i).lower j + 2 * (D + R) < B.upper j - B.lower j)
    (hSep : ∀ i ∈ I, ∀ k ∈ I, i ≠ k → ∃ j,
      (T i).upper j + 2 * (D + R) + 1 ≤ (T k).lower j ∨
        (T k).upper j + 2 * (D + R) + 1 ≤ (T i).lower j) :
    RegionPathConnected LatticeUnitAdjacent
      (B.cells \ {u | ∃ i ∈ I, u ∈ cells a (T i) (q i) (y i)}) := by
  classical
  let collar (i : ι) := (clippedNeighborhood B (T i) (D + R)).cells \
    (cells a (T i) (q i) (y i) : Set (Site 2))
  apply regionPathConnected_remove_nodes_with_collars
    (fun u v ⟨j, hs, he⟩ => ⟨j, hs.symm, fun k hk => (he k hk).symm⟩)
    I (fun i => (cells a (T i) (q i) (y i) : Set (Site 2))) collar
  · intro u v hu hv
    exact B.unit_connected hu hv
  · intro i hi
    exact neighborhood_exterior_connected a ha (T i) B (q i) (y i) D R
      (hT i hi) (hFat i hi) (hQInside i hi) (hyInside i hi) hD hR (hQ i hi) (hy i hi) (hRoom i hi)
  · intro i hi
    exact neighborhood_exterior_nonempty a ha (T i) B (q i) (y i) D R
      (hT i hi) (hFat i hi) (hQInside i hi) (hyInside i hi) hD hR (hQ i hi) (hy i hi) (hRoom i hi)
  · intro i hi u hu
    have hEB := (clippedNeighborhood_nested B (T i) (D + R) (by omega) (hT i hi)).2
    refine ⟨fun j => ⟨(hEB j).1.trans (hu.1 j).1, (hu.1 j).2.trans_le (hEB j).2.2⟩, ?_⟩
    rintro ⟨k, hk, huk⟩
    by_cases he : i = k
    · subst k
      exact hu.2 huk
    obtain ⟨j, hs | hs⟩ := hSep i hi k hk he
    · have hj := hu.1 j
      have hb := min_le_right (B.upper j) ((T i).upper j + (D + R) + 1)
      have hkH := ((hull a (T k) (q k) (y k)).mem_finsetCells_iff _).mp
        (hull_contains a (T k) (q k) (y k) huk) j
      have hkB := hull_local_bound a (T k) (q k) (y k) D R hD hR (hFat k hk) (hQ k hk) (hy k hk) j
      change _ ∧ u j < min (B.upper j) ((T i).upper j + (D + R) + 1) at hj
      omega
    · have hj := hu.1 j
      have hb := le_max_right (B.lower j) ((T i).lower j - (D + R) - 1)
      have hkH := ((hull a (T k) (q k) (y k)).mem_finsetCells_iff _).mp
        (hull_contains a (T k) (q k) (y k) huk) j
      have hkB := hull_local_bound a (T k) (q k) (y k) D R hD hR (hFat k hk) (hQ k hk) (hy k hk) j
      change max (B.lower j) ((T i).lower j - (D + R) - 1) ≤ u j ∧ _ at hj
      omega
  · intro i hi u v hu _ hv huv
    exact neighborhood_exposed_frontier a (T i) B (q i) (y i) D R hD hR (hFat i hi)
      (hQ i hi) (hy i hi) hu hv huv

end ContinuousRectangleTilings.TerminalEscapes
