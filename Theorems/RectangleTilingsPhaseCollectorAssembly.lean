import Theorems.RectangleTilingsPhaseCollectorReadback

/-! Stitch an arbitrary-residue phase collector from its literal positive charts. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

/-- The two caps are part of the projected wrapper. After filling the
central phase exterior, restore that wrapper around the original physical
columns. All terms are actual regions in the original four-dimensional box. -/
theorem TwoAxisCondition.finish_phaseCollector_with_caps_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) (axis : Fin 3) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (A : HalfOpenLatticeBox 3) (time : ℤ) (height : ℕ) (hHeight : (M : ℕ) ∣ height)
    (start : ℤ) (blocks : ℕ) (hAL : A.lower axis ≤ start)
    (hAU : start + ((blocks * (M : ℕ) : ℕ) : ℤ) ≤ A.upper axis)
    (hOrdered : ∀ j, A.lower j ≤ A.upper j) (middle physical foreign : Finset (Site 3))
    (target : Finset (Site 4)) :
    let normal := movie.succAbove axis
    let finish := start + ((blocks * (M : ℕ) : ℕ) : ℤ)
    let cap := phaseCapCells A axis start finish
    let wrapper := cap ∪ middle
    let Q := ContinuousRectangleTilings.deleteAxisPalette P movie
    let full := extrudedBox movie time height A
    let blocked := extrudedRegion movie time height (wrapper ∪ foreign)
    let central := extrudedRegion normal start (blocks * (M : ℕ)) (projectedLatticeBox full normal).finsetCells
    middle ⊆ (A.axisSlab axis start finish).finsetCells →
    finiteRegionCharge Q middle = 0 →
    physical ⊆ wrapper →
    finiteRegionCharge Q (A.finsetCells \ physical) = 0 →
    Disjoint physical foreign →
    finiteRegionCharge Q (wrapper ∩ foreign) = 0 →
    Disjoint target (extrudedRegion movie time height wrapper) →
    (finiteRegionCharge Q ((wrapper \ physical) \ foreign) = 0 →
      FiniteRegionTiling Q ((wrapper \ physical) \ foreign)) →
    FiniteRegionTiling P (central \ ((blocked.filter fun u => start ≤ u normal ∧ u normal < finish) ∪ target)) →
    FiniteRegionTiling P
      (full.finsetCells \ ((target ∪ extrudedRegion movie time height foreign) ∪ extrudedRegion movie time height physical)) := by
  intro normal finish cap wrapper Q full blocked central hMiddle hMiddleCharge hPhysical hRaw hPhysicalForeign
    hForeign hTarget hWrapperFill hCentral
  have hFinish : start ≤ finish := by
    change start ≤ start + ((blocks * (M : ℕ) : ℕ) : ℤ)
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hMPeriod : (M : ℤ) ∣ finish - start := by
    dsimp only [finish]
    rw [add_sub_cancel_left]
    exact Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _)
  have hQ (R : Box 3) (hR : R ∈ Q) (j : Fin 3) : (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact hM T hT (movie.succAbove j)
  obtain ⟨hD, hCaps⟩ := phaseCaps_partition A axis start finish hAL hFinish hAU
  have hW : wrapper ⊆ A.finsetCells := by
    rw [← hCaps]
    exact Finset.union_subset Finset.subset_union_left (hMiddle.trans Finset.subset_union_right)
  have hRegion : (wrapper \ physical) \ foreign = wrapper \ (physical ∪ (wrapper ∩ foreign)) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto
  have hZF : finiteRegionCharge Q ((wrapper \ physical) \ foreign) = 0 := by
    rw [hRegion]
    exact (hP.deleteAxisPalette movie).phaseCapWrapper_residual_charge_zero_three M hQ A axis start finish
      hOrdered hAL hFinish hAU hMPeriod middle physical (wrapper ∩ foreign)
      hMiddle hMiddleCharge (hPhysical.trans hW) hRaw
      (Finset.union_subset hPhysical Finset.inter_subset_left)
      (hPhysicalForeign.mono_right Finset.inter_subset_right) hForeign
  have hCapsCovered (u : Site 4) (hu : u ∈ full.finsetCells)
      (hCap : u normal < start ∨ finish ≤ u normal) : u ∈ blocked := by
    have hu' := (mem_extrudedRegion movie time height A.finsetCells u).mp
      ((extrudedRegion_box movie time height A).symm ▸ hu)
    have hLeft := (A.mem_finsetCells_iff (movie.removeNth u)).mp hu'.2.2
    change (movie.removeNth u) axis < start ∨ finish ≤ (movie.removeNth u) axis at hCap
    have hInCap : movie.removeNth u ∈ cap := by
      rcases hCap with h | h
      · exact Finset.mem_union_left _ ((A.mem_axisSlab_finsetCells axis (A.lower axis) start _).mpr
          ⟨(hLeft axis).1, h, fun j _ => hLeft j⟩)
      · exact Finset.mem_union_right _ ((A.mem_axisSlab_finsetCells axis finish (A.upper axis) _).mpr
          ⟨h, (hLeft axis).2, fun j _ => hLeft j⟩)
    exact (mem_extrudedRegion _ _ _ _ _).mpr
      ⟨hu'.1, hu'.2.1, Finset.mem_union_left _ (Finset.mem_union_left _ hInCap)⟩
  have hLow : full.lower normal ≤ start := by
    simpa only [full, normal, extrudedBox_transverse_lower] using hAL
  have hHigh : finish ≤ full.upper normal := by
    simpa only [full, normal, extrudedBox_transverse_upper] using hAU
  have hExact := phaseStrip_readback_of_reservedCaps full normal start (blocks * (M : ℕ)) hLow hHigh
    blocked target hCapsCovered
  have hExt : extrudedRegion movie time height (wrapper ∪ foreign) =
      extrudedRegion movie time height wrapper ∪ extrudedRegion movie time height foreign := by
    ext u
    simp only [mem_extrudedRegion, Finset.mem_union]
    tauto
  rw [hExact, ← extrudedRegion_box, show blocked = _ from hExt] at hCentral
  have hChange : (extrudedRegion movie time height wrapper ∪ extrudedRegion movie time height foreign) ∪ target =
      (target ∪ extrudedRegion movie time height foreign) ∪ extrudedRegion movie time height wrapper := by
    ac_rfl
  rw [hChange] at hCentral
  rw [← extrudedRegion_box]
  exact finish_with_projected_phaseWrapper_four movie time height A.finsetCells wrapper physical foreign target
    (fun R hR => (hM R hR movie).trans hHeight) hW hPhysical hTarget (hWrapperFill hZF) hCentral

end ContinuousRectangleTilings

