import Theorems.RectangleTilingsPaletteBoundaryGaps

/-!
# Fully admissible actual compact holes

The real crossing set and regulated endpoint separation identify the
displayed cut plane. Every actual nonempty compact owner fragment then
satisfies the terminal bounded-hole predicate, including all medium gaps.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem DirectionalHoleKind.requiredGap_le_medium {movie : Fin 4}
    (kind : DirectionalHoleKind movie) {g0 G : ℕ} (hG : g0 ≤ G) (i : Fin 4) :
    kind.requiredGap g0 G i ≤ G := by
  by_cases hi : i = movie
  · simpa only [requiredGap, if_pos hi] using hG
  · simp only [requiredGap, if_neg hi]
    cases kind with
    | bounded => exact le_rfl
    | movieLong => exact le_rfl
    | baseRun axis haxis =>
      change (if i = axis then g0 else G) ≤ G
      split_ifs <;> omega

theorem ActualPrivateCompactComponent.cut_axis_crosses_center
    {nearFactor gap M padding extent pitch clearance componentSlot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B componentSlot)
    (hnear : 6 ≤ nearFactor) (hextent : extent ≤ gap)
    (i : Fin 4) (hi : i ∈ actualCoreCuts F x B) :
    (B.translate C.placement.shift).lower i ≤ C.packet.center i ∧
      C.packet.center i ≤ (B.translate C.placement.shift).upper i := by
  obtain ⟨_, level, hl, hcross⟩ := Finset.mem_filter.mp hi
  have hj := C.levels i hi
  have ht := C.placement.palette.cut_tube i hi
  have hend := C.placement.cut_endpoints i hi
  simp only [actualCorePaletteBase, if_pos hi] at ht
  rw [hend.1, hend.2] at ht
  have he : level = C.junction i := by
    by_contra hn
    have hs := actualEndpointLevels_separated F x 3 B.lower hnear i hl hj hn
    have hb : (extent : ℤ) ≤ gap := by exact_mod_cast hextent
    have hdiff : |level - C.junction i| ≤ (extent : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    omega
  change (B.translate C.placement.shift).lower i ≤ actualCorePaletteBase C.stratum C.junction i ∧
    actualCorePaletteBase C.stratum C.junction i ≤ (B.translate C.placement.shift).upper i
  simp only [actualCorePaletteBase, if_pos hi]
  rw [hend.1, hend.2]
  constructor <;> omega

theorem ActualPrivateCompactComponent.directional_bounded_fragment
    {nearFactor gap M padding extent pitch clearance componentSlot slots g0 B0 G : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B componentSlot)
    (movie : Fin 4) (terminal : ℕ) (owner : Site 4)
    (hne : ∃ z, z ∈ (B.translate C.placement.shift).cells ∧ z ∈ (F.boxAt x owner).cells)
    (hg0 : 0 < g0) (hmin : g0 ≤ padding) (hpadgap : padding ≤ gap) (hB0 : extent ≤ B0)
    (hs : componentSlot < slots) (hfactor : 12 ≤ nearFactor) (hG : g0 ≤ G)
    (hclear : G ≤ clearance) (hcut : extent + G ≤ gap)
    (hbudget : paletteTubeRadius slots pitch clearance + G ≤ gap) :
    DirectionalHoleAdmissible (F.boxAt x owner)
      (literalBoxIntersection (B.translate C.placement.shift) (F.boxAt x owner))
      movie terminal g0 B0 G .bounded := by
  have hw := C.owner_fragment_widths owner hpadgap hne
  have hmin' : (g0 : ℤ) ≤ padding := by exact_mod_cast hmin
  have hB0' : (extent : ℤ) ≤ B0 := by exact_mod_cast hB0
  have hg0' : (0 : ℤ) < g0 := by exact_mod_cast hg0
  refine ⟨?_, fun i => hmin'.trans (hw i).1, ?_, ?_⟩
  · intro i
    change (F.boxAt x owner).lower i ≤ max _ _ ∧ max _ _ ≤ min _ _ ∧ min _ _ ≤ (F.boxAt x owner).upper i
    have hwidth : (padding : ℤ) ≤ min ((B.translate C.placement.shift).upper i) ((F.boxAt x owner).upper i) -
      max ((B.translate C.placement.shift).lower i) ((F.boxAt x owner).lower i) := (hw i).1
    exact ⟨le_max_right _ _, by omega, min_le_right _ _⟩
  · exact fun i => (hw i).2.trans hB0'
  · have hcross : ∀ (k : Fin C.packet.packet.count) i, (CoreRodPaletteKind.core (actualCoreCuts F x B)).IsCutAxis i →
        (C.packet.packet.box k).lower i ≤ C.packet.center i ∧ C.packet.center i ≤ (C.packet.packet.box k).upper i := by
      intro k i hi
      exact C.cut_axis_crosses_center (by omega) (by omega) i hi
    intro i
    have hgaps := C.packet.bounded_axis_fragment_boundary_gaps hs hfactor hclear hcut hbudget hcross
      (0 : Fin 1) owner hne i trivial
    have hreq : ((DirectionalHoleKind.bounded : DirectionalHoleKind movie).requiredGap g0 G i : ℤ) ≤ G := by
      exact_mod_cast (DirectionalHoleKind.bounded : DirectionalHoleKind movie).requiredGap_le_medium hG i
    exact ⟨hgaps.1.imp id (fun h => hreq.trans h), hgaps.2.imp id (fun h => hreq.trans h)⟩

end ContinuousRectangleTilings
