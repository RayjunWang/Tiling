import Theorems.RectangleTilingsPositiveSpinePhaseNativeGeometry

/-! Recover the original literal physical owners and phased native
boxes from the positive normal-first spine.
-/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical

theorem PositivePhaseSpine.nativeFirst_literalMetadata
    {Q : Finset (Box 3)} (axis : Fin 3) (f : Fin 2 ≃ Fin 2) (A : HalfOpenLatticeBox 3)
    (lo hi : ℤ) (M fine : ℕ) (physical outside : Finset (Site 3)) :
    let e := phaseNativeFirstEquiv axis f
    let normalized := A.reindex e
    ∀ {ν : Type} [Fintype ν] (F : ν → HalfOpenLatticeBox 3),
    PositivePhaseSpine Q normalized lo hi M fine normalized.lower
      (reindexRegion e physical) outside F →
    let native := fun p => (F p).reindex e.symm
    (∀ p, (native p).IsNestedIn (A.axisSlab axis lo hi) ∧
      (native p).lower axis ≡ lo [ZMOD (M : ℤ)] ∧ (native p).upper axis ≡ lo [ZMOD (M : ℤ)]) ∧
      physical ⊆ phaseCapCells A axis lo hi ∪ Finset.univ.biUnion (fun p => (native p).finsetCells) ∧
      physical ⊆ A.finsetCells := by
  intro e normalized ν inst F S native
  have hInverse : normalized.reindex e.symm = A := by
    apply HalfOpenLatticeBox.ext <;> funext j
    all_goals simp only [normalized, HalfOpenLatticeBox.reindex, reindexSite_apply, Equiv.apply_symm_apply]
  have hCaps : reindexRegion e.symm (phaseCapCells normalized 0 lo hi) = phaseCapCells A axis lo hi := by
    rw [phaseCaps_reindex, hInverse]
    change phaseCapCells A (e 0) lo hi = _
    rw [phaseNativeFirstEquiv_zero]
  have subset_reindex {U V : Finset (Site 3)} (h : U ⊆ V) : reindexRegion e.symm U ⊆ reindexRegion e.symm V := by
    intro u hu
    rw [mem_reindexRegion] at hu ⊢
    exact h hu
  refine ⟨?_, ?_, ?_⟩
  · intro p
    have hn := (S.normal p).1.reindex e.symm
    have hSlab : (normalized.axisSlab 0 lo hi).reindex e.symm = A.axisSlab axis lo hi := by
      rw [HalfOpenLatticeBox.reindex_axisSlab, hInverse]
      change A.axisSlab (e 0) lo hi = _
      rw [phaseNativeFirstEquiv_zero]
    rw [hSlab] at hn
    have hPhase := (S.normal p).2
    have hNormal := phaseNativeFirst_normal_lower_upper (F p) axis f
    exact ⟨hn, hNormal.1.symm ▸ hPhase.1, hNormal.2.symm ▸ hPhase.2⟩
  · have h := subset_reindex S.physicalInWrapper
    rw [reindexRegion_symm_reindex, reindexRegion_union, hCaps, reindexRegion_biUnion] at h
    simp_rw [← HalfOpenLatticeBox.reindex_finsetCells] at h
    exact h
  · have h := subset_reindex S.physicalInAmbient
    rw [reindexRegion_symm_reindex, ← HalfOpenLatticeBox.reindex_finsetCells, hInverse] at h
    exact h

end ContinuousRectangleTilings
