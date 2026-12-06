import Theorems.RectangleTilingsConstructedCollaredCap
import Theorems.RectangleTilingsLiteralArrayStages
import Theorems.RectangleTilingsLongHoleExport

/-! Literal array-stage certificates for an inward-facing outer cap. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

/-- A compiled inward cap is a final array stage on the whole ambient base.
Its logical reserve is exactly the literal physical columns and ports. -/
theorem finalStage_of_compiledCap {ι : Type*}
    (I : Finset ι) (a : ι → Atom P)
    (start : ℤ) (height : ℕ) (base physical : Finset (Site 3)) (ports : Finset (Site 4))
    (hScale : 0 < scale) (hHeight : 0 < height) (hPhysical : physical ⊆ base)
    (hType : ∀ p ∈ I, (a p).height = height)
    (hPair : (I : Set ι).PairwiseDisjoint (fun p => (arrayFootprint movie (a p) scale).finsetCells))
    (hDisjoint : Disjoint (arrayInputPrefix I movie scale start a) ports)
    (hSub : arrayInputPrefix I movie scale start a ∪ ports ⊆ extrudedRegion movie start height (base \ physical))
    (hFill : FiniteRegionTiling P (extrudedRegion movie start height (base \ physical) \
      (arrayInputPrefix I movie scale start a ∪ ports))) :
    ∃ A : ArrayBoundary P movie scale,
      A.carriers.card = I.card ∧
      (∀ p ∈ A.carriers, A.height p = height) ∧
      A.below start = arrayInputPrefix I movie scale start a ∧
      PositiveArrayStage base A (ArrayBoundary.empty P movie scale)
        (extrudedRegion movie start height physical ∪ ports) start height := by
  obtain ⟨A, hCard, _, hBelow, _, hAtoms⟩ := ArrayBoundary.exists_of_placed I a hScale hPair
  let full := extrudedRegion movie start height base
  let holes := extrudedRegion movie start height physical
  let residual := extrudedRegion movie start height (base \ physical)
  have hA (p : ArrayCarrier P) (hp : p ∈ A.carriers) : A.height p = height := by
    obtain ⟨q, hq, he⟩ := hAtoms p hp
    exact (congrArg Atom.height he).trans (hType q hq)
  have hResidual : residual = full \ holes := extrudedRegion_sdiff_set movie start height base physical
  have hInput : A.below start ⊆ residual := (hBelow start).symm ▸ (Finset.subset_union_left.trans hSub)
  have hPorts : ports ⊆ residual := Finset.subset_union_right.trans hSub
  have hHole : holes ⊆ full := by
    intro u hu
    obtain ⟨hlo, hhi, hx⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hlo, hhi, hPhysical hx⟩
  have hFit : A.Fits base height := by
    intro p hp
    refine ⟨(hA p hp).le, ?_⟩
    intro v hv
    let u : Site 4 := Fin.insertNth (α := fun _ : Fin 4 => ℤ) movie start v
    have hu : u ∈ extrudedRegion movie start (A.atom p).height (arrayFootprint movie (A.atom p) scale).finsetCells := by
      apply (mem_projectedRegionSlice movie start _ _).mp
      apply (mem_projectedRegionSlice_extrudedRegion movie start start _ _ _).mpr
      exact ⟨⟨le_rfl, by change start < start + (A.height p : ℤ); rw [hA p hp]; exact lt_add_of_pos_right _ (by exact_mod_cast hHeight)⟩, hv⟩
    have hMem : u ∈ A.below start := Finset.mem_biUnion.mpr ⟨p, hp, hu⟩
    have hFree := hInput hMem
    change u ∈ extrudedRegion movie start height (base \ physical) at hFree
    have he := ((mem_projectedRegionSlice_extrudedRegion movie start start height _ v).mp
      ((mem_projectedRegionSlice movie start _ _).mpr hFree)).2
    exact (Finset.mem_sdiff.mp he).1
  have hNoOutput : (ArrayBoundary.empty P movie scale).above start height = ∅ := by
    simp [ArrayBoundary.above, ArrayBoundary.empty, arrayOutputTail]
  have hHoleIn : Disjoint holes (A.below start) := by
    rw [hResidual] at hInput
    exact Finset.sdiff_disjoint.symm.mono_right hInput
  have hPortIn : Disjoint ports (A.below start) := by
    rw [hBelow start]
    exact hDisjoint.symm
  refine ⟨A, hCard, hA, hBelow start, hFit, by simp [ArrayBoundary.Fits, ArrayBoundary.empty], ?_, ?_, ?_, ?_⟩
  · rw [hResidual] at hPorts
    exact Finset.union_subset hHole (hPorts.trans Finset.sdiff_subset)
  · rw [hNoOutput]
    simp
  · rw [hNoOutput, Finset.union_empty]
    exact Finset.disjoint_union_left.mpr ⟨hHoleIn, hPortIn⟩
  · rw [hNoOutput, Finset.union_empty, hBelow start]
    have hEQ : full \ ((holes ∪ ports) ∪ arrayInputPrefix I movie scale start a) =
        residual \ (arrayInputPrefix I movie scale start a ∪ ports) := by
      have hSplit : (full \ holes) \ (arrayInputPrefix I movie scale start a ∪ ports) =
          full \ (holes ∪ (arrayInputPrefix I movie scale start a ∪ ports)) :=
        sdiff_sdiff _ _ _
      rw [hResidual, hSplit]
      simp only [Finset.union_assoc, Finset.union_comm, Finset.union_left_comm]
    rw [hEQ]
    exact hFill

end ContinuousRectangleTilings.ProjectedArray
