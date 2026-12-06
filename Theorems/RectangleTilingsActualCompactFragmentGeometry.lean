import Theorems.RectangleTilingsDirectionalModuli

/-!
# Actual compact owner-fragment widths and finite hole counts

Original endpoint padding is retained against every actual chart plane,
including interior cut planes. Consequently every nonempty fragment of
the genuinely relocated compact carrier has its fixed physical minimum.
Its bounded side catalogue and the correction-carrier count precede `G`.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem ActualPrivateCompactComponent.owner_fragment_widths
    {nearFactor gap M padding extent pitch clearance componentSlot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B componentSlot)
    (owner : Site 4) (hpad : padding ≤ gap)
    (hne : ∃ z, z ∈ (B.translate C.placement.shift).cells ∧ z ∈ (F.boxAt x owner).cells) :
    ∀ i, (padding : ℤ) ≤
        (literalBoxIntersection (B.translate C.placement.shift) (F.boxAt x owner)).upper i -
          (literalBoxIntersection (B.translate C.placement.shift) (F.boxAt x owner)).lower i ∧
      (literalBoxIntersection (B.translate C.placement.shift) (F.boxAt x owner)).upper i -
          (literalBoxIntersection (B.translate C.placement.shift) (F.boxAt x owner)).lower i ≤ (extent : ℤ) := by
  obtain ⟨z, hzB, hzH⟩ := hne
  have hzS : z ∈ C.stratum.box.cells := by
    intro i
    have hn := C.placement.nested i
    exact ⟨hn.1.trans (hzB i).1, (hzB i).2.trans_le hn.2.2⟩
  have he : F.boxAt x z = F.boxAt x owner := F.boxAt_agrees_on_box x hzH
  have hHchart : F.boxAt x owner ∈ nearbyAssignedBoxes F x 3 B.lower :=
    he ▸ nearbyAssignedBoxes_mem F x 3 B.lower z (C.stratum.near z hzS)
  have hHS : F.boxAt x owner ∈ actualCarrierSlots F x (runGeometryCells C.stratum.box) :=
    Finset.mem_image.mpr ⟨z, (mem_runGeometryCells _ _).mpr hzS, he⟩
  intro i
  have hwidth : (B.translate C.placement.shift).upper i - (B.translate C.placement.shift).lower i =
      B.upper i - B.lower i := by
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply]
    ring
  change (padding : ℤ) ≤ min ((B.translate C.placement.shift).upper i) ((F.boxAt x owner).upper i) -
      max ((B.translate C.placement.shift).lower i) ((F.boxAt x owner).lower i) ∧ _
  constructor
  · by_cases hi : i ∈ actualCoreCuts F x B
    · obtain ⟨hl, hu⟩ := C.placement.cut_endpoints i hi
      rw [hl, hu]
      have hLower : (F.boxAt x owner).lower i ∈ actualEndpointLevels F x 3 B.lower i :=
        (mem_actualEndpointLevels F x 3 B.lower i _).mpr ⟨_, hHchart, Or.inl rfl⟩
      have hUpper : (F.boxAt x owner).upper i ∈ actualEndpointLevels F x 3 B.lower i :=
        (mem_actualEndpointLevels F x 3 B.lower i _).mpr ⟨_, hHchart, Or.inr rfl⟩
      have hOwnWidth : (padding : ℤ) ≤ (F.boxAt x owner).upper i - (F.boxAt x owner).lower i := by
        have hp : (padding : ℤ) ≤ (gap : ℤ) := by exact_mod_cast hpad
        exact hp.trans (F.boxAt_width x owner i).1.le
      apply fat_interval_intersection _ _ _ _ _ (C.original_minimum i) hOwnWidth
        ⟨(C.original_padding i _ hUpper).1, (C.original_padding i _ hLower).2⟩
      have hz := hzB i
      rw [hl, hu] at hz
      have hz' := hzH i
      omega
    · have hf := C.stratum.full_normal_owner_interval i hi hHS
      have hn := C.placement.nested i
      rw [min_eq_left (hn.2.2.trans hf.2), max_eq_left (hf.1.trans hn.1), hwidth]
      exact C.original_minimum i
  · have hmin := min_le_left ((B.translate C.placement.shift).upper i) ((F.boxAt x owner).upper i)
    have hmax := le_max_left ((B.translate C.placement.shift).lower i) ((F.boxAt x owner).lower i)
    have hb := C.original_bound i
    change min _ _ - max _ _ ≤ (extent : ℤ)
    omega

theorem ActualPrivateCompactComponent.positive_family_carrier_count_le
    {nearFactor gap M padding extent pitch clearance componentSlot a K slots : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B componentSlot)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (hB : ∀ j, B.lower j < B.upper j)
    (route : ∀ i (_hD : 0 < (C.placement.move i).distance),
      CommonIntervalOwnerRouting F x P (C.placement.move i).hull (C.placement.move i).axis
        (fun E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis => E.val))
    (slot : ActualCompactCorrectionRequest C → Fin slots)
    (chosen : ∀ r, ActualCompactCorrectionChoice C hM route a K r (slot r).val) :
    C.packet.packet.count + (∑ r : ActualCompactCorrectionRequest C, (chosen r).packet.packet.count) ≤
      1 + (8 * (actualCoarseChartBound 4 3) ^ 2) * K := by
  change 1 + (∑ r : ActualCompactCorrectionRequest C, (chosen r).packet.packet.count) ≤ _
  have hsum : (∑ r : ActualCompactCorrectionRequest C, (chosen r).packet.packet.count) ≤
      Fintype.card (ActualCompactCorrectionRequest C) * K := by
    calc
      _ ≤ ∑ _r : ActualCompactCorrectionRequest C, K := Finset.sum_le_sum (fun r _ => (chosen r).count_le)
      _ = _ := by simp
  exact Nat.add_le_add_left (hsum.trans (Nat.mul_le_mul_right K (C.correctionRequest_card_le hB))) 1

end ContinuousRectangleTilings
