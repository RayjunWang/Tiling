import Theorems.RectangleTilingsProtectedFamilyOverlay

/-!
# Actual finite owner windows for normalized protected families

Only canonical source anchors within `(R+3)*scale` can meet an owner.
Packing these anchors into actual regulated boxes bounds their number by
the existing scale independent chart bound. Carrier counts multiply by
the per-source bound, with no finite-range-selection cardinal in the bound.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

section

variable {nearFactor gap window extent pitch clearance : ℕ}
    {P : Finset (Box 4)} {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (family : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacketFamily P movie window extent pitch clearance)

def positiveFamilyOwnerSources (R : ℕ) (x : FreeBinaryShift 4) (owner : Site 4) : Finset (Site 4) :=
  ((latticeCube 4 ((R + 3) * F.scale)).image (fun z => owner + z)).filter
    (fun p => (family x p).packets.Nonempty)

theorem mem_positiveFamilyOwnerSources (R : ℕ) (x : FreeBinaryShift 4) (owner p : Site 4) :
    p ∈ positiveFamilyOwnerSources F family R x owner ↔
      CoordinateDistLE ((R + 3) * F.scale) p owner ∧ (family x p).packets.Nonempty := by
  simp only [positiveFamilyOwnerSources, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hp⟩
    exact ⟨by simpa only [CoordinateDistLE, Pi.add_apply, add_sub_cancel_left]
      using (mem_latticeCube z).mp hz, hp⟩
  · rintro ⟨hp, hn⟩
    exact ⟨⟨p - owner, (coordinateDistLE_iff_sub_mem_cube p owner).mp hp, by abel⟩, hn⟩

theorem positiveFamilyOwnerSources_card_le
    (hcanonical : ∀ x p, (family x p).packets.Nonempty → (F.boxAt x p).lower = p)
    (R : ℕ) (x : FreeBinaryShift 4) (owner : Site 4) :
    (positiveFamilyOwnerSources F family R x owner).card ≤ actualCoarseChartBound 4 (R + 3) := by
  have hi := Finset.card_le_card_of_injOn (fun p => F.boxAt x p)
    (s := positiveFamilyOwnerSources F family R x owner)
    (t := nearbyAssignedBoxes F x (R + 3) owner) (by
      intro p hp
      exact nearbyAssignedBoxes_mem F x (R + 3) owner p
        ((mem_positiveFamilyOwnerSources F family R x owner p).mp hp).1) (by
      intro p hp q hq he
      have hp' := hcanonical x p ((mem_positiveFamilyOwnerSources F family R x owner p).mp hp).2
      have hq' := hcanonical x q ((mem_positiveFamilyOwnerSources F family R x owner q).mp hq).2
      exact hp'.symm.trans ((congrArg HalfOpenLatticeBox.lower he).trans hq'))
  exact hi.trans (nearbyAssignedBoxes_card_le F x (R + 3) owner)

theorem positiveFamilyOwnerSources_carrierCount_le
    (hcanonical : ∀ x p, (family x p).packets.Nonempty → (F.boxAt x p).lower = p)
    (B : ℕ) (hcount : ∀ x p, (family x p).carrierCount ≤ B)
    (R : ℕ) (x : FreeBinaryShift 4) (owner : Site 4) :
    (∑ p ∈ positiveFamilyOwnerSources F family R x owner, (family x p).carrierCount) ≤
      actualCoarseChartBound 4 (R + 3) * B := by
  calc
    _ ≤ ∑ _p ∈ positiveFamilyOwnerSources F family R x owner, B :=
      Finset.sum_le_sum (fun p _ => hcount x p)
    _ = (positiveFamilyOwnerSources F family R x owner).card * B := by simp
    _ ≤ _ := Nat.mul_le_mul_right B (positiveFamilyOwnerSources_card_le F family hcanonical R x owner)

theorem positive_family_contributing_source
    {R : ℕ} (hwindow : window ≤ R * F.scale) {x : FreeBinaryShift 4}
    {owner p z : Site 4} (hz : z ∈ (family x p).positiveRegion.atAnchor p)
    (hzo : z ∈ (F.boxAt x owner).cells) :
    p ∈ positiveFamilyOwnerSources F family R x owner := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
  have hnear : CoordinateDistLE (R * F.scale) (p + w) p := by
    intro i
    have hb := (mem_latticeCube w).mp ((family x p).positiveRegion.bound w hw) i
    have hW : (window : ℤ) ≤ R * F.scale := by exact_mod_cast hwindow
    simpa only [Pi.add_apply, add_sub_cancel_left] using hb.trans hW
  have hpnear : CoordinateDistLE ((R + 3) * F.scale) p owner :=
    (hnear.symm.triangle (actual_coarse_site_near_reference F x owner hzo)).mono (by nlinarith)
  have hn : (family x p).packets.Nonempty := by
    obtain ⟨U, hU, _⟩ := Finset.mem_biUnion.mp hw
    exact ⟨U, hU⟩
  exact (mem_positiveFamilyOwnerSources F family R x owner p).mpr ⟨hpnear, hn⟩

def positiveFamilyOwnerUnion (R : ℕ) (x : FreeBinaryShift 4) (owner : Site 4) : Finset (Site 4) :=
  (positiveFamilyOwnerSources F family R x owner).biUnion (fun p => (family x p).positiveRegion.atAnchor p)

theorem positiveFamilyOwnerUnion_covers_iff {R : ℕ} (hwindow : window ≤ R * F.scale)
    (x : FreeBinaryShift 4) (owner z : Site 4) (hzo : z ∈ (F.boxAt x owner).cells) :
    z ∈ positiveFamilyOwnerUnion F family R x owner ↔ ∃ p, z ∈ (family x p).positiveRegion.atAnchor p := by
  constructor
  · intro hz
    obtain ⟨p, _, hz⟩ := Finset.mem_biUnion.mp hz
    exact ⟨p, hz⟩
  · rintro ⟨p, hz⟩
    exact Finset.mem_biUnion.mpr ⟨p, positive_family_contributing_source F family hwindow hz hzo, hz⟩

/-- The finite physical owner complement is exactly the residual used by
the assembly API after translating the owner to its lower corner. -/
theorem positiveFamilyOwnerUnion_residualCells
    {R : ℕ} (hwindow : window ≤ R * F.scale)
    (prescribed : FreeBinaryShift 4 → Site 4 → Option (AnchoredBox P))
    (hnone : ∀ x u, prescribed x u = none ↔ ¬ ∃ p, u ∈ (family x p).positiveRegion.atAnchor p)
    (x : FreeBinaryShift 4) (owner : Site 4) :
    F.residualCells prescribed x owner =
      ((F.boxAt x owner).finsetCells \ positiveFamilyOwnerUnion F family R x owner).image
        (fun z => -(F.boxAt x owner).lower + z) := by
  unfold RegulatedFaceFamily.residualCells
  have he : (F.boxAt x owner).finsetCells.filter (fun z => prescribed x z = none) =
      (F.boxAt x owner).finsetCells \ positiveFamilyOwnerUnion F family R x owner := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hz, hp⟩
      exact ⟨hz, fun hu => (hnone x z).mp hp
        ((positiveFamilyOwnerUnion_covers_iff F family hwindow x owner z
          (((F.boxAt x owner).mem_finsetCells_iff z).mp hz)).mp hu)⟩
    · rintro ⟨hz, hp⟩
      exact ⟨hz, (hnone x z).mpr (fun hu => hp
        ((positiveFamilyOwnerUnion_covers_iff F family hwindow x owner z
          (((F.boxAt x owner).mem_finsetCells_iff z).mp hz)).mpr hu))⟩
  dsimp only
  rw [he]
  apply Finset.image_congr
  intro z _
  abel

end

end ContinuousRectangleTilings
