import Theorems.RectangleTilingsChronologicalArrayMovie

/-! Restore selected parts of positively filled long physical wrappers. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem FiniteRegionTiling.biUnion_relative {d : ℕ} {P : Finset (Box d)} {ι : Type*}
    (I : Finset ι) (outer inner : ι → Finset (Site d))
    (hOuter : (I : Set ι).PairwiseDisjoint outer)
    (hSub : ∀ p ∈ I, inner p ⊆ outer p)
    (hTile : ∀ p ∈ I, FiniteRegionTiling P (outer p \ inner p)) :
    FiniteRegionTiling P (I.biUnion outer \ I.biUnion inner) := by
  have hExact : I.biUnion (fun p => outer p \ inner p) = I.biUnion outer \ I.biUnion inner := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨p, hp, hv, hn⟩
      refine ⟨⟨p, hp, hv⟩, ?_⟩
      rintro ⟨q, hq, hu⟩
      by_cases h : p = q
      · subst q
        exact hn hu
      · exact Finset.disjoint_left.mp (hOuter hp hq h) hv (hSub q hq hu)
    · rintro ⟨⟨p, hp, hv⟩, hn⟩
      exact ⟨p, hp, hv, fun h => hn ⟨p, hp, h⟩⟩
  rw [← hExact]
  exact FiniteRegionTiling.biUnion I _ (fun _ hp _ hq hn =>
    (hOuter hp hq hn).mono Finset.sdiff_subset Finset.sdiff_subset) hTile

namespace ProjectedArray.PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}

/-- Replacing a reserved enclosure by its literal holes and output
ports leaves the array boundaries at the same anchors and heights. -/
theorem refineReserve {A B : ArrayBoundary P movie scale} {start : ℤ} {height : ℕ}
    {keep outer inner : Finset (Site 4)}
    (h : PositiveArrayStage base A B (keep ∪ outer) start height)
    (hKeep : Disjoint keep outer) (hInner : inner ⊆ outer) (hTile : FiniteRegionTiling P (outer \ inner)) :
    PositiveArrayStage base A B (keep ∪ inner) start height := by
  have hRead : keep ∪ outer = (keep ∪ inner) ∪ (outer \ inner) := by
    rw [Finset.union_assoc, Finset.union_comm inner, Finset.sdiff_union_of_subset hInner]
  rw [hRead] at h
  have hD : Disjoint (keep ∪ inner) (outer \ inner) := Finset.disjoint_union_left.mpr
    ⟨hKeep.mono_right Finset.sdiff_subset, Finset.sdiff_disjoint.symm⟩
  exact h.restoreReserve hD hTile

/-- All of the selected enclosures may be replaced at once. Each
literal wrapper can span several already joined movie stages. -/
theorem refineReserve_family {ι : Type*}
    {A B : ArrayBoundary P movie scale} {start : ℤ} {height : ℕ} {keep : Finset (Site 4)}
    (I : Finset ι) (outer physical ports : ι → Finset (Site 4))
    (hStage : PositiveArrayStage base A B (keep ∪ I.biUnion outer) start height)
    (hKeep : Disjoint keep (I.biUnion outer))
    (hOuter : (I : Set ι).PairwiseDisjoint outer)
    (hSub : ∀ p ∈ I, physical p ∪ ports p ⊆ outer p)
    (hTile : ∀ p ∈ I, FiniteRegionTiling P (outer p \ (physical p ∪ ports p))) :
    PositiveArrayStage base A B (keep ∪ ((I.biUnion physical) ∪ (I.biUnion ports))) start height := by
  let inner (p : ι) := physical p ∪ ports p
  have hRead : I.biUnion inner = I.biUnion physical ∪ I.biUnion ports := by
    ext v
    simp only [inner, Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨p, hp, (hv | hv)⟩
      · exact Or.inl ⟨p, hp, hv⟩
      · exact Or.inr ⟨p, hp, hv⟩
    · rintro (⟨p, hp, hv⟩ | ⟨p, hp, hv⟩)
      · exact ⟨p, hp, Or.inl hv⟩
      · exact ⟨p, hp, Or.inr hv⟩
  rw [← hRead]
  apply hStage.refineReserve hKeep
  · exact Finset.biUnion_subset.mpr (fun p hp => (hSub p hp).trans
      (fun _ h => Finset.mem_biUnion.mpr ⟨p, hp, h⟩))
  · exact FiniteRegionTiling.biUnion_relative I outer inner hOuter hSub hTile

end ProjectedArray.PositiveArrayStage
end ContinuousRectangleTilings
