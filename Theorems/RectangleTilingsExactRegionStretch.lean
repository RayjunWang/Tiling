import Theorems.RectangleTilingsExactStretching

/-! Stretch a finite tiled region together with every literal omitted box. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {d : ℕ}

private def stretchedUnit (φ : Fin d → ℤ → ℤ) (u : Site d) : HalfOpenLatticeBox d :=
  stretchedLatticeBox φ ⟨u, fun j => u j + 1⟩

def stretchFiniteRegion (φ : Fin d → ℤ → ℤ) (U : Finset (Site d)) : Finset (Site d) :=
  U.biUnion fun u => (stretchedUnit φ u).finsetCells

private theorem stretchedUnit_unique {φ : Fin d → ℤ → ℤ} (hφ : ∀ j, StrictMono (φ j))
    {u v z : Site d} (hu : z ∈ (stretchedUnit φ u).finsetCells) (hv : z ∈ (stretchedUnit φ v).finsetCells) :
    u = v := by
  funext j
  have hu' := ((stretchedUnit φ u).mem_finsetCells_iff z).mp hu j
  have hv' := ((stretchedUnit φ v).mem_finsetCells_iff z).mp hv j
  change φ j (u j) ≤ z j ∧ z j < φ j (u j + 1) at hu'
  change φ j (v j) ≤ z j ∧ z j < φ j (v j + 1) at hv'
  rcases lt_trichotomy (u j) (v j) with h | h | h
  · have hm := (hφ j).monotone (show u j + 1 ≤ v j by omega)
    omega
  · exact h
  · have hm := (hφ j).monotone (show v j + 1 ≤ u j by omega)
    omega

theorem stretchFiniteRegion_box (φ : Fin d → ℤ → ℤ) (hφ : ∀ j, StrictMono (φ j))
    (B : HalfOpenLatticeBox d) :
    stretchFiniteRegion φ B.finsetCells = (stretchedLatticeBox φ B).finsetCells :=
  stretchedLatticeBox_gridPartition φ hφ B

theorem stretchFiniteRegion_mono (φ : Fin d → ℤ → ℤ) :
    Monotone (stretchFiniteRegion φ) := by
  intro U V h u hu
  obtain ⟨v, hv, hu⟩ := Finset.mem_biUnion.mp hu
  exact Finset.mem_biUnion.mpr ⟨v, h hv, hu⟩

theorem stretchFiniteRegion_biUnion {ι : Type*} (φ : Fin d → ℤ → ℤ)
    (I : Finset ι) (U : ι → Finset (Site d)) :
    stretchFiniteRegion φ (I.biUnion U) = I.biUnion (fun i => stretchFiniteRegion φ (U i)) := by
  ext u
  simp only [stretchFiniteRegion, Finset.mem_biUnion]
  exact ⟨fun ⟨v, ⟨i, hi, hv⟩, hu⟩ => ⟨i, hi, v, hv, hu⟩,
    fun ⟨i, hi, v, hv, hu⟩ => ⟨v, ⟨i, hi, hv⟩, hu⟩⟩

theorem stretchFiniteRegion_union (φ : Fin d → ℤ → ℤ) (U V : Finset (Site d)) :
    stretchFiniteRegion φ (U ∪ V) = stretchFiniteRegion φ U ∪ stretchFiniteRegion φ V := by
  ext u
  simp only [stretchFiniteRegion, Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro ⟨v, hv | hv, hu⟩
    · exact Or.inl ⟨v, hv, hu⟩
    · exact Or.inr ⟨v, hv, hu⟩
  · rintro (⟨v, hv, hu⟩ | ⟨v, hv, hu⟩)
    · exact ⟨v, Or.inl hv, hu⟩
    · exact ⟨v, Or.inr hv, hu⟩

theorem stretchFiniteRegion_disjoint {φ : Fin d → ℤ → ℤ} (hφ : ∀ j, StrictMono (φ j))
    {U V : Finset (Site d)} (h : Disjoint U V) :
    Disjoint (stretchFiniteRegion φ U) (stretchFiniteRegion φ V) := by
  apply Finset.disjoint_left.mpr
  intro z hz ht
  obtain ⟨u, hu, hzu⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨v, hv, hzv⟩ := Finset.mem_biUnion.mp ht
  have he := stretchedUnit_unique hφ hzu hzv
  exact Finset.disjoint_left.mp h hu (he.symm ▸ hv)

theorem stretchFiniteRegion_sdiff (φ : Fin d → ℤ → ℤ) (hφ : ∀ j, StrictMono (φ j))
    (U V : Finset (Site d)) :
    stretchFiniteRegion φ (U \ V) = stretchFiniteRegion φ U \ stretchFiniteRegion φ V := by
  ext u
  simp only [stretchFiniteRegion, Finset.mem_biUnion, Finset.mem_sdiff]
  constructor
  · rintro ⟨v, ⟨hv, hn⟩, hu⟩
    refine ⟨⟨v, hv, hu⟩, ?_⟩
    rintro ⟨w, hw, hwu⟩
    exact hn ((stretchedUnit_unique hφ hu hwu).symm ▸ hw)
  · rintro ⟨⟨v, hv, hu⟩, hn⟩
    exact ⟨v, ⟨hv, fun hw => hn ⟨v, hw, hu⟩⟩, hu⟩

theorem stretchFiniteRegion_inter (φ : Fin d → ℤ → ℤ) (hφ : ∀ j, StrictMono (φ j))
    (U V : Finset (Site d)) :
    stretchFiniteRegion φ (U ∩ V) = stretchFiniteRegion φ U ∩ stretchFiniteRegion φ V := by
  ext u
  simp only [stretchFiniteRegion, Finset.mem_biUnion, Finset.mem_inter]
  constructor
  · rintro ⟨v, ⟨hU, hV⟩, hu⟩
    exact ⟨⟨v, hU, hu⟩, ⟨v, hV, hu⟩⟩
  · rintro ⟨⟨v, hv, hu⟩, ⟨w, hw, hwu⟩⟩
    exact ⟨v, ⟨hv, (stretchedUnit_unique hφ hu hwu).symm ▸ hw⟩, hu⟩

theorem FiniteRegionTiling.stretchFiniteRegion {P : Finset (Box d)} {U : Finset (Site d)}
    (h : FiniteRegionTiling P U) (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (φ : Fin d → ℤ → ℤ) (hφ : ∀ j, StrictMono (φ j))
    (hPhase : ∀ j, AdmissibleChargeMesh M (φ j)) :
    FiniteRegionTiling P (ContinuousRectangleTilings.stretchFiniteRegion φ U) := by
  classical
  obtain ⟨T, hDisjoint, hCover⟩ := h
  rw [← hCover, stretchFiniteRegion_biUnion]
  apply FiniteRegionTiling.biUnion
  · intro a ha b hb hab
    exact stretchFiniteRegion_disjoint hφ (hDisjoint ha hb hab)
  · intro A _
    have hCells : A.latticeBounds.finsetCells = A.finsetCells := by
      ext u
      rw [HalfOpenLatticeBox.mem_finsetCells_iff, AnchoredBox.mem_finsetCells_iff, A.latticeBounds_cells]
    rw [← hCells, stretchFiniteRegion_box φ hφ]
    have hOrdered (j : Fin d) : A.latticeBounds.lower j ≤ A.latticeBounds.upper j := by
      change A.anchor j ≤ A.anchor j + (A.tile.val j : ℤ)
      exact le_add_of_nonneg_right (Int.natCast_nonneg _)
    have hDvd (j : Fin d) : (A.tile.val j : ℤ) ∣ A.latticeBounds.upper j - A.latticeBounds.lower j := by
      change (A.tile.val j : ℤ) ∣ A.anchor j + (A.tile.val j : ℤ) - A.anchor j
      simp
    obtain ⟨tiles, _, hd, hc⟩ := exists_stretchedGridTiling A.tile M (hM _ A.tile.property) φ hPhase
      (fun j => (hφ j).monotone) A.latticeBounds hOrdered hDvd
    exact ⟨tiles, hd, hc⟩

end ContinuousRectangleTilings
