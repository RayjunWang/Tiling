import Theorems.RectangleTilingsTaggedMacroCurrent

/-!
# Exact finite current indexed by completed-carrier lower corners

Each completed class has a unique literal lower-corner index. Finite-region
currents can therefore use the same representatives as the actual owner
catalogues, with no quotient-class multiplicity and no lost phase.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem exists_mergedLowerCorner {d : ℕ} {mark : Site d → Fin d → Prop}
    (hexcl : MarkedPlaneExclusion mark) (u : Site d) :
    ∃ r, MergedLowerCorner mark r ∧ MacroMergeEquivalent mark u r := by
  obtain ⟨B, _, _, hclass⟩ := macroMergeClass_is_finite_block hexcl u
  have hu := (hclass u).mpr (MacroMergeEquivalent.refl _ _)
  have hr : B.Contains B.lower := fun i => ⟨le_rfl, (hu i).1.trans (hu i).2⟩
  have hur := (hclass B.lower).mp hr
  refine ⟨B.lower, ?_, hur⟩
  intro w hw i
  exact ((hclass w).mpr (hur.trans hw) i).1

def canonicalMergedLower {d : ℕ} {mark : Site d → Fin d → Prop}
    (hexcl : MarkedPlaneExclusion mark) (u : Site d) : Site d :=
  (exists_mergedLowerCorner hexcl u).choose

theorem canonicalMergedLower_spec {d : ℕ} {mark : Site d → Fin d → Prop}
    (hexcl : MarkedPlaneExclusion mark) (u : Site d) :
    MergedLowerCorner mark (canonicalMergedLower hexcl u) ∧
      MacroMergeEquivalent mark u (canonicalMergedLower hexcl u) :=
  (exists_mergedLowerCorner hexcl u).choose_spec

theorem canonicalMergedLower_eq_iff {d : ℕ} {mark : Site d → Fin d → Prop}
    (hexcl : MarkedPlaneExclusion mark) (u r : Site d) (hr : MergedLowerCorner mark r) :
    canonicalMergedLower hexcl u = r ↔ MacroMergeEquivalent mark r u := by
  have h := canonicalMergedLower_spec hexcl u
  constructor
  · intro he
    exact he ▸ h.2.symm
  · intro he
    exact (hr.unique h.1 (he.trans h.2)).symm

def regionLowerCornerRepresentatives {d : ℕ} (R : Box d) (phase : Offset R)
    {mark : Site d → Fin d → Prop} (hexcl : MarkedPlaneExclusion mark) (S : Finset (Site d)) : Finset (Site d) :=
  S.image (fun z => canonicalMergedLower hexcl (periodicGridEquiv R phase z).1)

theorem mem_regionLowerCornerRepresentatives_lower {d : ℕ} (R : Box d) (phase : Offset R)
    {mark : Site d → Fin d → Prop} (hexcl : MarkedPlaneExclusion mark) (S : Finset (Site d))
    {r : Site d} (hr : r ∈ regionLowerCornerRepresentatives R phase hexcl S) : MergedLowerCorner mark r := by
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hr
  exact (canonicalMergedLower_spec hexcl _).1

theorem sum_lowerCornerRepresentativePieces {d : ℕ} {A : Type*} [AddCommMonoid A]
    (R : Box d) (phase : Offset R) {mark : Site d → Fin d → Prop}
    (hexcl : MarkedPlaneExclusion mark) (S : Finset (Site d)) (charge : Site d → A) :
    (∑ r ∈ regionLowerCornerRepresentatives R phase hexcl S,
      ∑ z ∈ representativeCarrierPiece mark R phase S r, charge z) = ∑ z ∈ S, charge z := by
  have h := Finset.sum_fiberwise_of_maps_to
    (s := S) (t := regionLowerCornerRepresentatives R phase hexcl S)
    (fun z hz => Finset.mem_image_of_mem
      (fun z => canonicalMergedLower hexcl (periodicGridEquiv R phase z).1) hz) charge
  change (∑ r ∈ regionLowerCornerRepresentatives R phase hexcl S,
    ∑ z ∈ S.filter (fun z => canonicalMergedLower hexcl (periodicGridEquiv R phase z).1 = r), charge z) = _ at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro r hr
  have hlower := mem_regionLowerCornerRepresentatives_lower R phase hexcl S hr
  congr 1
  ext z
  simp only [representativeCarrierPiece, Finset.mem_filter,
    canonicalMergedLower_eq_iff hexcl _ r hlower]

theorem periodicGrid_index_anchor_near_site {d meshBound : ℕ} (R : Box d) (phase : Offset R)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (z : Site d) :
    CoordinateDistLE meshBound (periodicGridAnchor R phase (periodicGridEquiv R phase z).1) z := by
  have h := (periodicGridEquiv R phase).symm_apply_apply z
  rw [periodicGridEquiv_symm_apply] at h
  intro i
  have hi := congrFun h i
  have ho0 : (0 : ℤ) ≤ (((periodicGridEquiv R phase z).2 i).val : ℤ) := Nat.cast_nonneg _
  have ho : (((periodicGridEquiv R phase z).2 i).val : ℤ) < (R i : ℤ) := by
    exact_mod_cast ((periodicGridEquiv R phase z).2 i).isLt
  have hm : (R i : ℤ) ≤ (meshBound : ℤ) := by exact_mod_cast hmesh i
  simp only [Pi.add_apply, offsetVector] at hi
  rw [abs_le]
  constructor <;> omega

theorem canonicalMergedLower_anchor_near_site {d meshBound : ℕ} (R : Box d) (phase : Offset R)
    {mark : Site d → Fin d → Prop} (hexcl : MarkedPlaneExclusion mark)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (z : Site d) :
    CoordinateDistLE (2 * meshBound)
      (periodicGridAnchor R phase (canonicalMergedLower hexcl (periodicGridEquiv R phase z).1)) z := by
  have hindex := (canonicalMergedLower_spec hexcl (periodicGridEquiv R phase z).1).2.distance_one hexcl
  have hgrid := periodicGridAnchor_distance R phase hmesh hindex.symm
  have h := hgrid.triangle (periodicGrid_index_anchor_near_site R phase hmesh z)
  exact h.mono (by omega)

theorem lowerCornerRepresentative_source_in_incoming_chart {d nearFactor gap meshBound reach margin : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hscale : meshBound ≤ F.scale) (reference : Site d)
    {r : Site d} (hr : r ∈ regionLowerCornerRepresentatives R phase hexcl (runGeometryCells (F.boxAt x reference))) :
    F.boxAt x (periodicGridAnchor R phase r) ∈ nearbyAssignedBoxes F x 5 reference := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr
  have hnear := (canonicalMergedLower_anchor_near_site R phase hexcl hmesh z).triangle
    (actual_coarse_site_near_reference F x reference ((mem_runGeometryCells _ _).mp hz))
  exact nearbyAssignedBoxes_mem F x 5 reference _ (hnear.mono (by nlinarith))

end ContinuousRectangleTilings
