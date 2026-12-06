import Theorems.RectangleTilingsFixedMeshStationaryRod
import Theorems.RectangleTilingsSharedWindowPlaneGrid

/-! The rounded rods use the same fixed cut sets as the endpoint-window charts. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings

theorem wallTrimmedGridCuts_mem_of_interior (lo hi phase z : ℤ) (mesh : ℕ)
    (hPhase : z ≡ phase [ZMOD (mesh : ℤ)]) (hl : (mesh : ℤ) ≤ z - lo) (hu : (mesh : ℤ) ≤ hi - z) :
    z ∈ wallTrimmedGridCuts lo hi phase mesh := by
  classical
  refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ?_))
  exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hPhase⟩

theorem fixedMeshRod_grid_readback (A R E : HalfOpenLatticeBox 3) (target : Fin 3)
    (phase : Site 3) (mesh : ℕ)
    (hGrid : ∀ j ≠ target,
      (if R.lower j = A.lower j then E.lower j = A.lower j
        else E.lower j ≡ phase j [ZMOD (mesh : ℤ)] ∧ (mesh : ℤ) ≤ E.lower j - A.lower j ∧
          (mesh : ℤ) ≤ A.upper j - E.lower j) ∧
      (if R.upper j = A.upper j then E.upper j = A.upper j
        else E.upper j ≡ phase j [ZMOD (mesh : ℤ)] ∧ (mesh : ℤ) ≤ A.upper j - E.upper j ∧
          (mesh : ℤ) ≤ E.upper j - A.lower j)) :
    ∀ j ≠ target,
      E.lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) mesh ∧
      E.upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) mesh := by
  intro j hj
  obtain ⟨hl, hu⟩ := hGrid j hj
  obtain ⟨hwL, hwU⟩ := wallTrimmedGridCuts_walls (A.lower j) (A.upper j) (phase j) mesh
  constructor
  · split_ifs at hl with h
    · rwa [hl]
    · exact wallTrimmedGridCuts_mem_of_interior _ _ _ _ _ hl.1 hl.2.1 hl.2.2
  · split_ifs at hu with h
    · rwa [hu]
    · exact wallTrimmedGridCuts_mem_of_interior _ _ _ _ _ hu.1 hu.2.2 hu.2.1

end ContinuousRectangleTilings
