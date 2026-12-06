import Theorems.RectangleTilingsProtectedFamilySelection

/-!
# The global positive field from selected protected packet families

Actual endpoint witnesses and sparse private indices imply disjointness
between different source anchors. Within one source, the normalized whole
family retains its disjointness certificate. The resulting positive field
therefore gives a continuous equivariant prescribed tile assignment.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Topology Classical

theorem protected_family_cross_anchor_disjoint
    {nearFactor gap A R window extent colors pitch clearance guard : ℕ}
    {P : Finset (Box 4)} {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (family : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacketFamily P movie window extent pitch clearance)
    (hwindow : window ≤ R * F.scale)
    (hreal : ∀ x p U, U ∈ (family x p).packets → ∀ i,
      p i + U.center i ∈ actualEndpointLevels F x A p i)
    (hproper : ∀ x p U, U ∈ (family x p).packets → U.kind.IsProper)
    (hslots : ∀ x p U, U ∈ (family x p).packets → ∃ c < colors, U.slot = 3 * c + 1)
    (hindices : ∀ x p q U V, U ∈ (family x p).packets → V ∈ (family x q).packets →
      p ≠ q → CoordinateDistLE ((2 * (R + 1)) * F.scale) q p → U.slot ≠ V.slot)
    (hfactor : 2 * A + 2 * (R + 1) ≤ nearFactor)
    (hclear : extent + guard ≤ clearance) (hguard : guard ≤ pitch)
    (hbudget : extent + guard + 2 * paletteTubeRadius colors (3 * pitch) clearance ≤ gap)
    (x : FreeBinaryShift 4) (p q : Site 4) (hpq : p ≠ q) :
    Disjoint ((family x p).positiveRegion.atAnchor p) ((family x q).positiveRegion.atAnchor q) := by
  apply Finset.disjoint_left.mpr
  intro z hzp hzq
  rw [RelativeProtectedPacketFamily.atAnchor_region] at hzp hzq
  obtain ⟨U, hU, hzU⟩ := Finset.mem_biUnion.mp hzp
  obtain ⟨V, hV, hzV⟩ := Finset.mem_biUnion.mp hzq
  let S := U.atAnchor F x p hwindow (hreal x p U hU)
  let T := V.atAnchor F x q hwindow (hreal x q V hV)
  have hzS : z ∈ S.region := by
    change z ∈ (U.atAnchor F x p hwindow (hreal x p U hU)).region
    rw [U.atAnchor_region]
    exact hzU
  have hzT : z ∈ T.region := by
    change z ∈ (V.atAnchor F x q hwindow (hreal x q V hV)).region
    rw [V.atAnchor_region]
    exact hzV
  obtain ⟨k, _, hzk⟩ := Finset.mem_biUnion.mp hzS
  obtain ⟨l, _, hzl⟩ := Finset.mem_biUnion.mp hzT
  have hzk' := ((S.packet.box k).mem_finsetCells_iff z).mp hzk
  have hzl' := ((T.packet.box l).mem_finsetCells_iff z).mp hzl
  obtain ⟨c, hc, hec⟩ := hslots x p U hU
  obtain ⟨e, he, hee⟩ := hslots x q V hV
  have hSk : CoreRodPalette (S.packet.box k) S.center (extent : ℤ) (pitch : ℤ)
      (clearance : ℤ) (3 * c + 1) U.kind := by
    rw [← hec]
    exact S.packet.palette k
  have hTl : CoreRodPalette (T.packet.box l) T.center (extent : ℤ) (pitch : ℤ)
      (clearance : ℤ) (3 * e + 1) V.kind := by
    rw [← hee]
    exact T.packet.palette l
  have hsep := actual_sparse_palette_separatedBy F x hSk hTl
    (fun i => lt_of_le_of_lt (hzk' i).1 (hzk' i).2)
    (fun i => lt_of_le_of_lt (hzl' i).1 (hzl' i).2)
    (hproper x q V hV) hc he S.levels T.levels (S.near k) (T.near l)
    (fun hclose hce => hindices x p q U V hU hV hpq hclose (by rw [hec, hee, hce]))
    hfactor hclear hguard hbudget
  exact Finset.disjoint_left.mp (hsep.disjoint_finsetCells (Nat.cast_nonneg _)) hzk hzl

theorem exists_protected_family_overlay_assignment
    {nearFactor gap A R window extent colors pitch clearance guard : ℕ}
    {P : Finset (Box 4)} {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (family : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacketFamily P movie window extent pitch clearance)
    (hwindow : window ≤ R * F.scale)
    (hreal : ∀ x p U, U ∈ (family x p).packets → ∀ i,
      p i + U.center i ∈ actualEndpointLevels F x A p i)
    (hproper : ∀ x p U, U ∈ (family x p).packets → U.kind.IsProper)
    (hslots : ∀ x p U, U ∈ (family x p).packets → ∃ c < colors, U.slot = 3 * c + 1)
    (hindices : ∀ x p q U V, U ∈ (family x p).packets → V ∈ (family x q).packets →
      p ≠ q → CoordinateDistLE ((2 * (R + 1)) * F.scale) q p → U.slot ≠ V.slot)
    (hfactor : 2 * A + 2 * (R + 1) ≤ nearFactor)
    (hclear : extent + guard ≤ clearance) (hguard : guard ≤ pitch)
    (hbudget : extent + guard + 2 * paletteTubeRadius colors (3 * pitch) clearance ≤ gap)
    (hl : ∀ p, IsLocallyConstant (fun x => family x p))
    (hs : ∀ g x p, family (shiftFree g x) (g + p) = family x p) :
    ∃ prescribed : FreeBinaryShift 4 → Site 4 → Option (AnchoredBox P),
      (∀ x u B, prescribed x u = some B → u ∈ B.cells ∧ ∀ v ∈ B.cells, prescribed x v = some B) ∧
      (∀ u, IsLocallyConstant (fun x => prescribed x u)) ∧
      (∀ g x u, prescribed (shiftFree g x) (g + u) = (prescribed x u).map (AnchoredBox.translate g)) ∧
      (∀ x u, prescribed x u = none ↔ ¬ ∃ p, u ∈ (family x p).positiveRegion.atAnchor p) := by
  apply exists_positive_overlay_assignment (fun x p => (family x p).positiveRegion.region) window
  · exact fun x p => (family x p).positiveRegion.tiling
  · exact fun x p => (family x p).positiveRegion.bound
  · exact protected_family_cross_anchor_disjoint F family hwindow hreal hproper hslots hindices
      hfactor hclear hguard hbudget
  · exact fun p => (hl p).comp (fun T => T.positiveRegion.region)
  · intro g x p
    rw [hs]

end ContinuousRectangleTilings
