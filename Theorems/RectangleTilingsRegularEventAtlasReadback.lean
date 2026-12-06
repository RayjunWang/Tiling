import Theorems.RectangleTilingsTwoSidedCohortAtlas
import Theorems.RectangleTilingsLiteralLeadAtlas

/-! Read the coarse atlas hypotheses directly from the actual placed regular layout. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.ProtectedNetworkLayout

variable {V E : Type} {mesh : ℕ}
  (L : ProtectedNetworkLayout V E (mesh : ℤ))

private theorem room_positive (hMesh : 0 < mesh) (v : V) :
    ∀ j, (L.room v).lower j < (L.room v).upper j := by
  intro j
  have hl := L.roomMargins v j (some false)
  have hc := L.roomMargins v j none
  have hu := L.roomMargins v j (some true)
  simp only [annularGridInterval] at hl hc hu
  have hp := Int.natCast_pos.mpr hMesh
  omega

private theorem corridorCore_positive (hMesh : 0 < mesh) (e : E) :
    ∀ j, (L.corridorCore e).lower j < (L.corridorCore e).upper j := by
  intro j
  have hp := Int.natCast_pos.mpr hMesh
  by_cases hj : j = L.axis e
  · rw [hj, (L.corridorShell e).lower_end, (L.corridorShell e).upper_end]
    have h := (L.corridorShell e).length
    omega
  · have h := (L.corridorShell e).transverse j hj none
    simp only [annularGridInterval] at h
    omega

private theorem roomCore_positive (hMesh : 0 < mesh) (v : V) :
    ∀ j, (L.roomCore v).lower j < (L.roomCore v).upper j := by
  intro j
  have h := L.roomMargins v j none
  simp only [annularGridInterval] at h
  have hp := Int.natCast_pos.mpr hMesh
  omega

private theorem corridor_positive (hMesh : 0 < mesh) (e : E) :
    ∀ j, (L.corridor e).lower j < (L.corridor e).upper j := by
  intro j
  have hc := L.corridorCore_positive hMesh e j
  have h := (L.corridorShell e).nested (Int.natCast_nonneg mesh) j
  omega

theorem regularAtlas_of_arena_margin [Fintype V] [Fintype E]
    (hMesh : 0 < mesh) (B : HalfOpenLatticeBox 3) (fat : ℕ)
    (hFat : 0 < fat)
    (hArena : L.arena ⊆ (⟨fun j => B.lower j + (fat : ℤ), fun j => B.upper j - (fat : ℤ)⟩ :
      HalfOpenLatticeBox 3).finsetCells)
    (hRoom : ∀ v j, ((mesh : ℤ) ∣ (L.room v).lower j) ∧ ((mesh : ℤ) ∣ (L.room v).upper j) ∧
      ((mesh : ℤ) ∣ (L.roomCore v).lower j) ∧ ((mesh : ℤ) ∣ (L.roomCore v).upper j))
    (hLink : ∀ t j, ((mesh : ℤ) ∣ (L.corridorCore t).lower j) ∧
      ((mesh : ℤ) ∣ (L.corridorCore t).upper j)) :
    (∀ v, (L.room v).IsNestedIn B ∧ (∀ j, (L.room v).lower j < (L.room v).upper j) ∧
      ProjectedRodExterior.NonspanningTwo B (L.room v) ∧
      (∀ j, IsCoarseAtlasCut B 0 mesh fat j ((L.room v).lower j) ∧
        IsCoarseAtlasCut B 0 mesh fat j ((L.room v).upper j)) ∧
      ∀ j, IsCoarseAtlasCut B 0 mesh fat j ((L.roomCore v).lower j) ∧
        IsCoarseAtlasCut B 0 mesh fat j ((L.roomCore v).upper j)) ∧
    ∀ t, (L.corridor t).IsNestedIn B ∧
      ∀ j, IsCoarseAtlasCut B 0 mesh fat j ((L.corridorCore t).lower j) ∧
        IsCoarseAtlasCut B 0 mesh fat j ((L.corridorCore t).upper j) := by
  classical
  let C : HalfOpenLatticeBox 3 := ⟨fun j => B.lower j + (fat : ℤ), fun j => B.upper j - (fat : ℤ)⟩
  have hfn := Int.natCast_nonneg fat
  have hfp := Int.natCast_pos.mpr hFat
  have roomIn (v : V) : (L.room v).finsetCells ⊆ C.finsetCells := by
    intro x hx
    apply hArena
    exact Finset.mem_biUnion.mpr ⟨Sum.inl v, Finset.mem_univ _, hx⟩
  have linkIn (t : E) : (L.corridor t).finsetCells ⊆ C.finsetCells := by
    intro x hx
    apply hArena
    exact Finset.mem_biUnion.mpr ⟨Sum.inr t, Finset.mem_univ _, hx⟩
  have fit {A : HalfOpenLatticeBox 3} (hPos : ∀ j, A.lower j < A.upper j) (hIn : A.finsetCells ⊆ C.finsetCells) :
      A.IsNestedIn B ∧ ∀ j, B.lower j + (fat : ℤ) ≤ A.lower j ∧ A.upper j + (fat : ℤ) ≤ B.upper j := by
    have h := HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset hPos hIn
    constructor
    · intro j
      obtain ⟨hl, hm, hh⟩ := h j
      change B.lower j + (fat : ℤ) ≤ A.lower j at hl
      change A.upper j ≤ B.upper j - (fat : ℤ) at hh
      exact ⟨by omega, hm, by omega⟩
    · intro j
      obtain ⟨hl, _, hh⟩ := h j
      change A.upper j ≤ B.upper j - (fat : ℤ) at hh
      exact ⟨hl, by omega⟩
  refine ⟨?_, ?_⟩
  · intro v
    have hr := fit (L.room_positive hMesh v) (roomIn v)
    have hc := fit (L.roomCore_positive hMesh v)
      (((L.roomMargins v).nested (Int.natCast_nonneg mesh)).finsetCells_subset.trans (roomIn v))
    refine ⟨hr.1, L.room_positive hMesh v, ?_,
      B.coarseAtlasCuts_zero_of_mesh_and_margin _ mesh fat (fun j => (L.room_positive hMesh v j).le)
        hr.2 (fun j => ⟨(hRoom v j).1, (hRoom v j).2.1⟩),
      B.coarseAtlasCuts_zero_of_mesh_and_margin _ mesh fat (fun j => (L.roomCore_positive hMesh v j).le)
        hc.2 (fun j => (hRoom v j).2.2)⟩
    exact ⟨0, 1, by decide, Or.inl (by have h := (hr.2 0).1; omega), Or.inl (by have h := (hr.2 1).1; omega)⟩
  · intro t
    have ht := fit (L.corridor_positive hMesh t) (linkIn t)
    have hc := fit (L.corridorCore_positive hMesh t)
      (((L.corridorShell t).nested (Int.natCast_nonneg mesh)).finsetCells_subset.trans (linkIn t))
    exact ⟨ht.1, B.coarseAtlasCuts_zero_of_mesh_and_margin _ mesh fat
      (fun j => (L.corridorCore_positive hMesh t j).le) hc.2 (hLink t)⟩

end ContinuousRectangleTilings.ProtectedNetworkLayout

