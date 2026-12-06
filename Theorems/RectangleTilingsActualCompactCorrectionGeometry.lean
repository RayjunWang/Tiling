import Theorems.RectangleTilingsActualCompactFamilyPlacement

/-!
# Actual compact correction routing geometry

Every nonzero move is in a genuinely free stratum coordinate. Its sweep
has invariant actual normal-owner intervals, and its common routing slots
are bounded by the original component's radius-three actual atlas. These
are consequences of the real private placement rather than routing inputs.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem ProtectedCoreRelocation.move_base_width {M : ℕ}
    {B stratum : HalfOpenLatticeBox 4} {center : Site 4} {extent pitch clearance padding : ℤ}
    {cuts : Finset (Fin 4)} {slot : ℕ}
    (T : ProtectedCoreRelocation M B stratum center extent pitch clearance padding cuts slot)
    (i j : Fin 4) :
    (T.move i).base.upper j - (T.move i).base.lower j = B.upper j - B.lower j := by
  have hs := congrArg (fun D : HalfOpenLatticeBox 4 => D.upper j - D.lower j) (T.source i)
  dsimp only at hs
  have he : (T.move i).base.upper j - (T.move i).base.lower j =
      (T.move i).source.upper j - (T.move i).source.lower j := by
    cases hf : (T.move i).forward
    · simp only [SignedCompactMove.source, hf, Bool.false_eq_true, if_false,
        HalfOpenLatticeBox.translate, Pi.add_apply]
      ring
    · simp only [SignedCompactMove.source, hf, if_true]
  rw [he, hs]
  simp only [signedCompactPaletteStage, HalfOpenLatticeBox.translate, Pi.add_apply]
  ring

theorem ProtectedCoreRelocation.move_base_nested {M : ℕ}
    {B stratum : HalfOpenLatticeBox 4} {center : Site 4} {extent pitch clearance padding : ℤ}
    {cuts : Finset (Fin 4)} {slot : ℕ}
    (T : ProtectedCoreRelocation M B stratum center extent pitch clearance padding cuts slot)
    (hB : B.IsNestedIn stratum) (i : Fin 4) : (T.move i).base.IsNestedIn stratum := by
  cases hf : (T.move i).forward
  · have h : (T.move i).target.IsNestedIn stratum :=
      (T.target i).symm ▸ signedCompactPaletteStage_nested B stratum T.shift hB T.nested (i.val + 1)
    simpa only [SignedCompactMove.target, hf, Bool.false_eq_true, if_false] using h
  · have h : (T.move i).source.IsNestedIn stratum :=
      (T.source i).symm ▸ signedCompactPaletteStage_nested B stratum T.shift hB T.nested i.val
    simpa only [SignedCompactMove.source, hf, if_true] using h

namespace ActualPrivateCompactComponent

variable {nearFactor gap M padding extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}

theorem move_axis_free (T : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot)
    (i : Fin 4) (hD : 0 < (T.placement.move i).distance) :
    (T.placement.move i).axis ∉ actualCoreCuts F x B := by
  rw [T.placement.axis i]
  intro hi
  have hz := T.placement.fixed i hi
  have hd := T.placement.distance i
  rw [hz] at hd
  simp only [Int.natAbs_zero] at hd
  omega

theorem move_base_near (T : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot)
    (i : Fin 4) : ∀ z ∈ (T.placement.move i).base.cells,
      CoordinateDistLE (3 * F.scale) z B.lower := by
  intro z hz
  apply T.stratum.near z
  intro j
  have hn := T.placement.move_base_nested T.stratum.nested i j
  exact ⟨hn.1.trans (hz j).1, (hz j).2.trans_le hn.2.2⟩

theorem move_commonSlots_card_le
    (T : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot)
    (i : Fin 4) (hpos : ∀ j, B.lower j < B.upper j) :
    Fintype.card (CommonIntervalSlot F x (T.placement.move i).hull (T.placement.move i).axis) ≤
      actualCoarseChartBound 4 3 := by
  apply compactRelocation_commonSlots_card_le F x (T.placement.move i).base
    (T.placement.move i).axis (T.placement.move i).distance 3 B.lower
  · have he := T.placement.move_base_width i (T.placement.move i).axis
    have hp := hpos (T.placement.move i).axis
    omega
  · exact T.move_base_near i

theorem move_full_normal_owner_interval
    (T : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot)
    (i : Fin 4) (hD : 0 < (T.placement.move i).distance)
    {E : HalfOpenLatticeBox 4}
    (hE : E ∈ actualCarrierSlots F x (runGeometryCells (T.placement.move i).hull)) :
    E.lower (T.placement.move i).axis ≤ (T.placement.move i).hull.lower (T.placement.move i).axis ∧
      (T.placement.move i).hull.upper (T.placement.move i).axis ≤ E.upper (T.placement.move i).axis := by
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hE
  have hz' := (mem_runGeometryCells _ _).mp hz
  have hzS : z ∈ T.stratum.box.cells := by
    intro j
    have hn := T.placement.sweep i j
    exact ⟨hn.1.trans (hz' j).1, (hz' j).2.trans_le hn.2.2⟩
  have hES : E ∈ actualCarrierSlots F x (runGeometryCells T.stratum.box) :=
    Finset.mem_image.mpr ⟨z, (mem_runGeometryCells _ _).mpr hzS, he⟩
  have hfull := T.stratum.full_normal_owner_interval _ (T.move_axis_free i hD) hES
  have hn := T.placement.sweep i (T.placement.move i).axis
  exact ⟨hfull.1.trans hn.1, hn.2.2.trans hfull.2⟩

end ActualPrivateCompactComponent

end ContinuousRectangleTilings
