import Theorems.RectangleTilingsActualCompleteSourceBalance

/-!
# Actual tagged source targets imply the complete positive-family balance

The canonical lower-corner reference is used only to apply the proved
macrocurrent identity. Real finite support transports its sum to any
reference of the same actual coarse owner. The family owner-vector
premise of the final assembly is therefore a conclusion.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem positive_family_vector_nonzero_witness
    {nearFactor gap regionWindow extent pitch clearance : ℕ} {P : Finset (Box 4)} {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (family : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacketFamily P movie regionWindow extent pitch clearance)
    (x : FreeBinaryShift 4) (p owner : Site 4)
    (hne : actualCarrierVector F x P ((family x p).positiveRegion.atAnchor p) (F.boxAt x owner) ≠ 0) :
    ∃ z, z ∈ (family x p).positiveRegion.atAnchor p ∧ z ∈ (F.boxAt x owner).cells := by
  have hfragment : (actualCarrierFragment F x ((family x p).positiveRegion.atAnchor p) (F.boxAt x owner)).Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    exact hne (by simp only [actualCarrierVector, he, finiteRegionCharge, Finset.sum_empty])
  obtain ⟨z, hz⟩ := hfragment
  have h := Finset.mem_filter.mp hz
  exact ⟨z, h.1, h.2 ▸ F.boxAt_contains x z⟩

theorem positive_family_vector_sum_eq_actualWindow
    {nearFactor gap regionWindow extent pitch clearance : ℕ} {P : Finset (Box 4)} {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (family : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacketFamily P movie regionWindow extent pitch clearance)
    (hwindow : regionWindow ≤ 11 * F.scale)
    (x : FreeBinaryShift 4) (owner reference : Site 4) (he : F.boxAt x reference = F.boxAt x owner) :
    (∑ p ∈ positiveFamilyOwnerSources F family 11 x owner,
      actualCarrierVector F x P ((family x p).positiveRegion.atAnchor p) (F.boxAt x owner)) =
      ∑ p ∈ actualRequestOwnerWindow F reference,
        actualCarrierVector F x P ((family x p).positiveRegion.atAnchor p) (F.boxAt x owner) := by
  apply sum_eq_of_same_nonzero_members
  intro p hn
  obtain ⟨z, hz, hzo⟩ := positive_family_vector_nonzero_witness F family x p owner hn
  have howner := positive_family_contributing_source F family hwindow hz hzo
  have hzref : z ∈ (F.boxAt x reference).cells := he.symm ▸ hzo
  have href := positive_family_contributing_source F family hwindow hz hzref
  have hnear := ((mem_positiveFamilyOwnerSources F family 11 x reference p).mp href).1
  have hmem : p ∈ actualRequestOwnerWindow F reference :=
    (mem_actualRequestOwnerWindow F reference p).mpr hnear
  exact iff_of_true howner hmem

theorem actual_family_vector_eq_shift_sourceTarget
    {nearFactor gap regionWindow extent pitch clearance : ℕ} {P : Finset (Box 4)} {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (family : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacketFamily P movie regionWindow extent pitch clearance)
    (target : FreeBinaryShift 4 → Site 4 → HalfOpenLatticeBox 4 → RectangleChargeRing P)
    (hcurrent : ∀ x p H, (family x p).positiveRegion.normalizedVector F x p H = target x p H)
    (x : FreeBinaryShift 4) (p : Site 4) (H : HalfOpenLatticeBox 4) :
    actualCarrierVector F x P ((family x p).positiveRegion.atAnchor p) H =
      chargeShift P p (target x p (H.translate (-p))) := by
  have h := hcurrent x p (H.translate (-p))
  change chargeShift P (-p) (actualCarrierVector F x P ((family x p).positiveRegion.atAnchor p)
    ((H.translate (-p)).translate p)) = _ at h
  simp only [HalfOpenLatticeBox.translate_add, add_neg_cancel, HalfOpenLatticeBox.translate_zero] at h
  have ht := congrArg (chargeShift P p) h
  rw [chargeShift_add, add_neg_cancel, chargeShift_zero] at ht
  exact ht

/-- Every protected family representing the actual complete source target
has the required literal positive union charge at every coarse owner. -/
theorem protected_family_balance_of_actual_tagged_current
    {nearFactor gap meshBound reach margin M base h0 A window N regionWindow extent pitch clearance : ℕ}
    {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (palette P : Finset (Box 4)) (a b : ℕ+) (c : Box 4 → ℤ)
    (hweights : (∑ R ∈ palette, ∑ e : MacroVariant 4,
      (c R * macroVariantWeight e) * (volume (expandedBox a b R e) : ℤ)) = 1)
    (hmesh : ∀ tag : MacroCoefficientCopy palette c, ∀ i, (tag.box a b i : ℕ) ≤ meshBound)
    (hscale : meshBound ≤ F.scale) (hreach : 2 * meshBound ≤ reach)
    (hexcl : ∀ (x : FreeBinaryShift 4) (tag : MacroCoefficientCopy palette c) (phase : Offset (tag.box a b)),
      MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (tag.box a b) phase reach margin))
    (selected : ∀ tag : MacroCoefficientCopy palette c, WholeClassSelectorFamily P (tag.box a b) M base h0 A window N)
    (hvalid : ∀ tag phase rank x p,
      WholeClassProfileSelectionValid F margin (fun x phase => hexcl x tag phase) phase rank x p
        (selected tag phase rank x p))
    (hP : TwoAxisCondition P) (hMpos : 0 < M)
    (hM : ∀ C ∈ P, ∀ i : Fin 4, (C i : ℕ) ∣ M)
    (hsize : 3 * F.scale + (base + M + h0) ≤ 11 * F.scale)
    (family : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacketFamily P movie regionWindow extent pitch clearance)
    (hwindow : regionWindow ≤ 11 * F.scale)
    (hcurrent : ∀ x p H, (family x p).positiveRegion.normalizedVector F x p H =
      taggedActualSourceTarget (reach := reach) F (fun tag : MacroCoefficientCopy palette c => tag.box a b)
        selected margin hM MacroCoefficientCopy.negative x p H)
    (x : FreeBinaryShift 4) (owner : Site 4) :
    (∑ p ∈ positiveFamilyOwnerSources F family 11 x owner,
      actualCarrierVector F x P ((family x p).positiveRegion.atAnchor p) (F.boxAt x owner)) =
        finiteRegionCharge P (F.boxAt x owner).finsetCells := by
  let reference := (F.boxAt x owner).lower
  have he : F.boxAt x reference = F.boxAt x owner := assignedBox_lower_reference F x ⟨owner, rfl⟩
  have href : (F.boxAt x reference).lower = reference := congrArg HalfOpenLatticeBox.lower he
  rw [positive_family_vector_sum_eq_actualWindow F family hwindow x owner reference he]
  simp_rw [actual_family_vector_eq_shift_sourceTarget F family _ hcurrent]
  rw [← he]
  have h := tagged_actual_source_target_owner_balance F x palette P a b c hweights hmesh hscale hreach
    hexcl selected hvalid hP hMpos hM reference href hsize
  simpa only [runGeometryCells_eq_finsetCells_palette] using h

end ContinuousRectangleTilings
