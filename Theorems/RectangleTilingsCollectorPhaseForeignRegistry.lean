import Theorems.RectangleTilingsProjectedPhaseInputs
import Theorems.RectangleTilingsPhaseAxisRotation
import Theorems.RectangleTilingsPuncturedBackground

/-! Register the original reserved continuing boxes and all original terminal keys
in a collector phase in its normal-first projected chart. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

def collectorPhaseForeign {ι τ : Type} (e : Fin 3 ≃ Fin 3)
    (E : ι → HalfOpenLatticeBox 3) (ends : τ → HalfOpenLatticeBox 3) :
    ι ⊕ τ → HalfOpenLatticeBox 3 :=
  Sum.elim (fun q => (E q).reindex e) (fun b => (ends b).reindex e)

def collectorPhaseForeignNormal {ι τ : Type} (e : Fin 3 ≃ Fin 3)
    (own : ι → Fin 3) (endNormal : τ → Fin 3) :
    ι ⊕ τ → Fin 3 := Sum.elim (fun q => e.symm (own q)) (fun p => e.symm (endNormal p))

theorem collectorPhaseForeign_reserved {ι τ : Type} (e : Fin 3 ≃ Fin 3)
    (I : Finset ι) (E : ι → HalfOpenLatticeBox 3) (ends : τ → HalfOpenLatticeBox 3) :
    (I.disjSum (∅ : Finset τ)).biUnion (fun q => (collectorPhaseForeign e E ends q).finsetCells) =
      reindexRegion e (I.biUnion (fun q => (E q).finsetCells)) := by
  rw [reindexRegion_biUnion]
  ext u
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨q | b, hq, hu⟩
    · exact ⟨q, Finset.inl_mem_disjSum.mp hq, by simpa [collectorPhaseForeign, HalfOpenLatticeBox.reindex_finsetCells] using hu⟩
    · exact (Finset.notMem_empty b (Finset.inr_mem_disjSum.mp hq)).elim
  · rintro ⟨q, hq, hu⟩
    exact ⟨.inl q, Finset.inl_mem_disjSum.mpr hq, by
      simpa [collectorPhaseForeign, HalfOpenLatticeBox.reindex_finsetCells] using hu⟩

theorem collectorPhaseRaw_reindex {κ : Type} [Fintype κ] (e : Fin 3 ≃ Fin 3)
    (raw : κ → HalfOpenLatticeBox 3) :
    (Finset.univ.biUnion (fun i => ((raw i).reindex e).finsetCells)) =
      reindexRegion e (Finset.univ.biUnion (fun i => (raw i).finsetCells)) := by
  rw [reindexRegion_biUnion]
  exact Finset.biUnion_congr rfl (fun i _ => HalfOpenLatticeBox.reindex_finsetCells (raw i) e)

theorem projectedPhaseInputs_of_collectorForeign {κ ι τ : Type} [Fintype κ]
    (A : HalfOpenLatticeBox 3) (raw : κ → HalfOpenLatticeBox 3)
    (I : Finset ι) (E : ι → HalfOpenLatticeBox 3) (T : Finset τ)
    (ends : τ → HalfOpenLatticeBox 3) (endNormal : τ → Fin 3)
    (axis : Fin 3) (e : Fin 3 ≃ Fin 3) (he : e 0 = axis)
    (own helper : ι → Fin 3) (lo hi : ℤ) (grid : Site 3)
    (M fine minimum oldBound rodBound earlyGap : ℕ) (guard width height : ℤ)
    (hOrder : ∀ j, A.lower j ≤ A.upper j)
    (hLo : A.lower axis ≤ lo) (hHi : hi ≤ A.upper axis) (hPhase : hi ≡ lo [ZMOD (M : ℤ)])
    (hHeight : height ≤ hi - lo) (hWidth : ∀ j ≠ axis, width ≤ A.upper j - A.lower j)
    (hNest : ∀ i, (raw i).IsNestedIn A)
    (hRawWidth : ∀ i j, (minimum : ℤ) ≤ (raw i).upper j - (raw i).lower j ∧
      (raw i).upper j - (raw i).lower j ≤ (oldBound : ℤ))
    (hRawWalls : ∀ i j, ((raw i).lower j = A.lower j ∨ guard ≤ (raw i).lower j - A.lower j) ∧
      ((raw i).upper j = A.upper j ∨ guard ≤ A.upper j - (raw i).upper j))
    (hRawPair : Pairwise fun i j => (raw i).SeparatedBy (raw j) guard)
    (hOldE : ∀ i q, q ∈ I → (raw i).SeparatedBy (E q) guard)
    (hOldEnd : ∀ i b, b ∈ T → (raw i).SeparatedBy (ends b) guard)
    (hE : ∀ q ∈ I, (E q).IsNestedIn A) (hEnd : ∀ b ∈ T, (ends b).IsNestedIn A)
    (hEWidth : ∀ q ∈ I, ∀ j ≠ own q, (E q).upper j - (E q).lower j ≤ (rodBound : ℤ))
    (hEndWidth : ∀ b ∈ T, ∀ j, j ≠ endNormal b → (ends b).upper j - (ends b).lower j ≤ (rodBound : ℤ))
    (hEWalls : ∀ q ∈ I, ∀ j ≠ own q, A.lower j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ (E q).lower j ∧
      (E q).upper j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ A.upper j)
    (hEndWalls : ∀ b ∈ T, ∀ j, j ≠ endNormal b → A.lower j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ (ends b).lower j ∧
      (ends b).upper j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ A.upper j)
    (hPeriod : ∀ q ∈ I, helper q ≠ axis ∧ (M : ℤ) ∣ (E q).upper (helper q) - (E q).lower (helper q))
    (hPair : (I : Set ι).Pairwise fun i j => (E i).SeparatedBy (E j) 1)
    (hGrid : ∀ q ∈ I, ∀ j ≠ axis,
      (E q).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (grid j) fine ∧
      (E q).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (grid j) fine)
    (hShape : ∀ q ∈ I,
      (((E q).upper axis ≤ A.lower axis ∨ lo ≤ (E q).lower axis) ∨
        (E q).lower axis ≤ A.lower axis ∧ lo ≤ (E q).upper axis) ∧
      (((E q).upper axis ≤ hi ∨ A.upper axis ≤ (E q).lower axis) ∨
        (E q).lower axis ≤ hi ∧ A.upper axis ≤ (E q).upper axis)) :
    ProjectedPhaseInputs (A.reindex e) (fun i => (raw i).reindex e) (I.disjSum T) (I.disjSum ∅)
      (collectorPhaseForeign e E ends) (collectorPhaseForeignNormal e own endNormal)
      (Sum.elim (fun q => e.symm (helper q)) (fun _ => 0))
      lo hi (fun j => grid (e j)) M fine minimum oldBound rodBound earlyGap guard width height := by
  have h0 : e.symm axis = 0 := by rw [← he, Equiv.symm_apply_apply]
  have hs (j : Fin 2) : e j.succ ≠ axis := fun h => j.succ_ne_zero (e.injective (h.trans he.symm))
  refine ⟨fun j => hOrder (e j), ?_, ?_, hPhase, hHeight, ?_, fun i => (hNest i).reindex e,
    fun i j => hRawWidth i (e j), fun i j => hRawWalls i (e j), fun _ _ hij => (hRawPair hij).reindex e,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change A.lower (e 0) ≤ lo
    rwa [he]
  · change hi ≤ A.upper (e 0)
    rwa [he]
  · intro j
    exact hWidth (e j.succ) (hs j)
  · intro i q hq
    cases q with
    | inl q => exact (hOldE i q (Finset.inl_mem_disjSum.mp hq)).reindex e
    | inr b => exact (hOldEnd i b (Finset.inr_mem_disjSum.mp hq)).reindex e
  · intro q hq
    cases q with
    | inl q => exact (hE q (Finset.inl_mem_disjSum.mp hq)).reindex e
    | inr b => exact (hEnd b (Finset.inr_mem_disjSum.mp hq)).reindex e
  · intro q hq j hj
    cases q with
    | inl q =>
      exact hEWidth q (Finset.inl_mem_disjSum.mp hq) (e j)
        (fun h => hj (e.apply_eq_iff_eq_symm_apply.mp h))
    | inr b => exact hEndWidth b (Finset.inr_mem_disjSum.mp hq) (e j) (fun h => hj (e.apply_eq_iff_eq_symm_apply.mp h))
  · intro q hq j hj
    cases q with
    | inl q =>
      exact hEWalls q (Finset.inl_mem_disjSum.mp hq) (e j)
        (fun h => hj (e.apply_eq_iff_eq_symm_apply.mp h))
    | inr b => exact hEndWalls b (Finset.inr_mem_disjSum.mp hq) (e j) (fun h => hj (e.apply_eq_iff_eq_symm_apply.mp h))
  · intro q hq
    cases q with
    | inl q => exact Finset.inl_mem_disjSum.mpr (Finset.inl_mem_disjSum.mp hq)
    | inr b => exact (Finset.notMem_empty b (Finset.inr_mem_disjSum.mp hq)).elim
  · intro q hq
    cases q with
    | inl q =>
      have h := hPeriod q (Finset.inl_mem_disjSum.mp hq)
      refine ⟨fun hEq => h.1 (by
        change e.symm (helper q) = 0 at hEq
        rw [← e.apply_symm_apply (helper q), hEq, he]), ?_⟩
      change (M : ℤ) ∣ (E q).upper (e (e.symm (helper q))) - (E q).lower (e (e.symm (helper q)))
      simpa only [Equiv.apply_symm_apply] using h.2
    | inr b => exact (Finset.notMem_empty b (Finset.inr_mem_disjSum.mp hq)).elim
  · intro q hq r hr hneq
    cases q with
    | inl q =>
      cases r with
      | inl r =>
        exact ((hPair (Finset.inl_mem_disjSum.mp hq) (Finset.inl_mem_disjSum.mp hr)
          (fun h => hneq (congrArg Sum.inl h))).reindex e).disjoint_finsetCells (by decide)
      | inr b => exact (Finset.notMem_empty b (Finset.inr_mem_disjSum.mp hr)).elim
    | inr b => exact (Finset.notMem_empty b (Finset.inr_mem_disjSum.mp hq)).elim
  · intro q hq j
    cases q with
    | inl q => exact hGrid q (Finset.inl_mem_disjSum.mp hq) (e j.succ) (hs j)
    | inr b => exact (Finset.notMem_empty b (Finset.inr_mem_disjSum.mp hq)).elim
  · intro q hq
    cases q with
    | inl q =>
      dsimp only [collectorPhaseForeign, Sum.elim_inl, HalfOpenLatticeBox.reindex, reindexSite_apply]
      rw [he]
      exact hShape q (Finset.inl_mem_disjSum.mp hq)
    | inr b => exact (Finset.notMem_empty b (Finset.inr_mem_disjSum.mp hq)).elim

end ContinuousRectangleTilings

