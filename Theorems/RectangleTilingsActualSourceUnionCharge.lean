import Theorems.RectangleTilingsRealizedMachineJoin

/-! The four actual source inventories are disjoint, so the scalar
balance is the charge of their literal union. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
  (W : ScheduledMovieRealization S)

theorem runChannels_subset_wrapped : W.runChannels ⊆ W.wrappedPhysical := by
  intro u hu
  obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
  exact Finset.mem_biUnion.mpr ⟨p.val, p.property.1, (W.physicalBox_eq_run p).symm ▸
    (W.packet p).footprint (Finset.mem_union_right _ hu)⟩

private theorem disjoint_slabs_of_order (movie : Fin 4)
    (a b : ℤ) (n m : ℕ) (F G : Finset (Site 3)) (h : a + (n : ℤ) ≤ b) :
    Disjoint (extrudedRegion movie a n F) (extrudedRegion movie b m G) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hX := ((mem_extrudedRegion movie a n F x).mp hx).2.1
  have hY := ((mem_extrudedRegion movie b m G x).mp hy).1
  exact (not_lt_of_ge (h.trans hY)) hX

theorem disjoint_source_reserves
    (left right middle : Finset (Site 4)) (room : Finset (Site 3))
    (middleStart : ℤ) (middleHeight : ℕ)
    (hStart : S.time.lo ≤ middleStart)
    (hEnd : middleStart + (middleHeight : ℤ) ≤ S.outsideStart) :
    let base := (projectedLatticeBox A movie).finsetCells
    let slabL := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabR := extrudedRegion movie S.outsideStart S.rightHeight base
    left ⊆ slabL → right ⊆ slabR → middle ⊆ extrudedRegion movie middleStart middleHeight room →
    Disjoint (W.wrappedPhysical ∩ slabL) left → Disjoint (W.wrappedPhysical ∩ slabR) right →
    Disjoint left right ∧ Disjoint (left ∪ right) W.runChannels ∧
      Disjoint ((left ∪ right) ∪ W.runChannels) middle := by
  intro base slabL slabR hL hR hM hWL hWR
  let core := extrudedRegion movie middleStart middleHeight room
  have hLM : Disjoint slabL core :=
    disjoint_slabs_of_order movie _ _ _ _ _ _ (S.leftHeight_end.symm ▸ hStart)
  have hMR : Disjoint core slabR := disjoint_slabs_of_order movie _ _ _ _ _ _ hEnd
  have hLR : Disjoint slabL slabR := by
    apply disjoint_slabs_of_order
    rw [S.leftHeight_end]
    unfold ScheduledDirectionalMovie.outsideStart
    omega
  have hRunWrap := W.runChannels_subset_wrapped
  have hRunOutside : W.runChannels ⊆ slabL ∪ slabR := by
    intro u hu
    exact W.reserveDifference_subset_outside
      (Finset.mem_sdiff.mpr ⟨hRunWrap hu,
        fun hv => Finset.disjoint_left.mp W.runChannels_disjoint_rawPhysical hv hu⟩)
  have hLW : Disjoint left W.wrappedPhysical := by
    apply Finset.disjoint_left.mpr
    intro u hu hw
    exact Finset.disjoint_left.mp hWL (Finset.mem_inter.mpr ⟨hw, hL hu⟩) hu
  have hRW : Disjoint right W.wrappedPhysical := by
    apply Finset.disjoint_left.mpr
    intro u hu hw
    exact Finset.disjoint_left.mp hWR (Finset.mem_inter.mpr ⟨hw, hR hu⟩) hu
  refine ⟨hLR.mono hL hR, Finset.disjoint_union_left.mpr ⟨hLW.mono_right hRunWrap, hRW.mono_right hRunWrap⟩,
    Finset.disjoint_union_left.mpr ⟨?_, ?_⟩⟩
  · exact Finset.disjoint_union_left.mpr ⟨hLM.mono hL hM, hMR.symm.mono hR hM⟩
  · exact (Finset.disjoint_union_left.mpr ⟨hLM, hMR.symm⟩).mono hRunOutside hM

theorem source_union_charge_zero
    {left right middle : Finset (Site 4)}
    (hApart : Disjoint left right ∧ Disjoint (left ∪ right) W.runChannels ∧
      Disjoint ((left ∪ right) ∪ W.runChannels) middle)
    (hCharge : finiteRegionCharge P left + finiteRegionCharge P right + finiteRegionCharge P W.runChannels +
      finiteRegionCharge P middle = 0) :
    finiteRegionCharge P (((left ∪ right) ∪ W.runChannels) ∪ middle) = 0 := by
  rw [finiteRegionCharge_union _ _ _ hApart.2.2,
    finiteRegionCharge_union _ _ _ hApart.2.1, finiteRegionCharge_union _ _ _ hApart.1]
  exact hCharge

end ContinuousRectangleTilings.ScheduledMovieRealization
