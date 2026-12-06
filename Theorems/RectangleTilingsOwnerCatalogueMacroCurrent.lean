import Theorems.RectangleTilingsRepresentativeMacroCurrent

/-!
# Exact incoming owner-catalogue current

Completed carriers are counted once at their real lower corner. Their
source owners lie in the actual five-scale incoming chart. Extending to
the complete finite owner domains adds only empty intersection pieces.
Grouping by joint fibres yields the exact full actual owner-vector sum.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem ownerRepresentative_source_assignment {d nearFactor gap reach margin : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (D : HalfOpenLatticeBox d)
    (hD : F.boxAt x D.lower = D) {u : Site d}
    (hu : u ∈ ownerRepresentatives F x R phase reach margin (actualOwnerIndexDomain F x R phase D.lower)) :
    F.boxAt x (periodicGridAnchor R phase u) = D := by
  have hI := (Finset.mem_filter.mp hu).1
  have hOwner := (mem_actualOwnerIndexDomain F x R phase D.lower u).mp hI
  exact (F.boxAt_agrees_on_box x hOwner).trans hD

def incomingOwnerRepresentatives {d nearFactor gap reach margin : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reference : Site d) : Finset (Site d) :=
  (nearbyAssignedBoxes F x 5 reference).biUnion (fun D =>
    ownerRepresentatives F x R phase reach margin (actualOwnerIndexDomain F x R phase D.lower))

theorem incomingOwnerRepresentatives_pairwiseDisjoint {d nearFactor gap reach margin : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reference : Site d) :
    (nearbyAssignedBoxes F x 5 reference : Set (HalfOpenLatticeBox d)).PairwiseDisjoint
      (fun D => ownerRepresentatives F x R phase reach margin (actualOwnerIndexDomain F x R phase D.lower)) := by
  intro D hD E hE hne
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have h₁ := ownerRepresentative_source_assignment F x R phase D
    (nearbyAssignedBoxes_lower_reference F x 5 reference hD) hu
  have h₂ := ownerRepresentative_source_assignment F x R phase E
    (nearbyAssignedBoxes_lower_reference F x 5 reference hE) hv
  exact hne (h₁.symm.trans h₂)

theorem regionLowerCornerRepresentatives_subset_incoming
    {d nearFactor gap meshBound reach margin : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hscale : meshBound ≤ F.scale) (reference : Site d) :
    regionLowerCornerRepresentatives R phase hexcl (runGeometryCells (F.boxAt x reference)) ⊆
      incomingOwnerRepresentatives (reach := reach) (margin := margin) F x R phase reference := by
  intro r hr
  let D := F.boxAt x (periodicGridAnchor R phase r)
  have hD := lowerCornerRepresentative_source_in_incoming_chart F x R phase hexcl hmesh hscale reference hr
  have href := nearbyAssignedBoxes_lower_reference F x 5 reference hD
  apply Finset.mem_biUnion.mpr
  refine ⟨D, hD, Finset.mem_filter.mpr ⟨?_, mem_regionLowerCornerRepresentatives_lower R phase hexcl _ hr⟩⟩
  apply (mem_actualOwnerIndexDomain F x R phase D.lower r).mpr
  rw [href]
  exact F.boxAt_contains x (periodicGridAnchor R phase r)

theorem representativeCarrierPiece_empty_outside_regionRepresentatives
    {d : ℕ} (R : Box d) (phase : Offset R) {mark : Site d → Fin d → Prop}
    (hexcl : MarkedPlaneExclusion mark) (S : Finset (Site d)) (u : Site d)
    (hu : MergedLowerCorner mark u) (hout : u ∉ regionLowerCornerRepresentatives R phase hexcl S) :
    representativeCarrierPiece mark R phase S u = ∅ := by
  ext z
  simp only [representativeCarrierPiece, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hz hrel
  apply hout
  exact Finset.mem_image.mpr ⟨z, hz, (canonicalMergedLower_eq_iff hexcl _ u hu).mpr hrel⟩

theorem incoming_ownerRepresentative_current {d nearFactor gap meshBound reach margin : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hscale : meshBound ≤ F.scale)
    (P : Finset (Box d)) (reference : Site d) :
    (∑ D ∈ nearbyAssignedBoxes F x 5 reference,
      ∑ u ∈ ownerRepresentatives F x R phase reach margin (actualOwnerIndexDomain F x R phase D.lower),
        finiteRegionCharge P (representativeCarrierPiece
          (MacroGridFaceMarked (F.boxAt x) R phase reach margin) R phase
          (runGeometryCells (F.boxAt x reference)) u)) =
            finiteRegionCharge P (runGeometryCells (F.boxAt x reference)) := by
  rw [← Finset.sum_biUnion (incomingOwnerRepresentatives_pairwiseDisjoint F x R phase reference)]
  let S := runGeometryCells (F.boxAt x reference)
  have hsub := regionLowerCornerRepresentatives_subset_incoming F x R phase hexcl hmesh hscale reference
  trans ∑ u ∈ regionLowerCornerRepresentatives R phase hexcl S,
    finiteRegionCharge P (representativeCarrierPiece
      (MacroGridFaceMarked (F.boxAt x) R phase reach margin) R phase S u)
  · symm
    apply Finset.sum_subset hsub
    intro u hu hout
    obtain ⟨D, _, huD⟩ := Finset.mem_biUnion.mp hu
    have he := representativeCarrierPiece_empty_outside_regionRepresentatives R phase hexcl S u
      (Finset.mem_filter.mp huD).2 hout
    rw [he]
    simp [finiteRegionCharge]
  · exact sum_lowerCornerRepresentativePieces R phase hexcl S _

/-- Each phase's full literal current equals the sum over the actual
finite incoming joint catalogues, before choosing any positive packets. -/
theorem incoming_actual_family_current {d nearFactor gap meshBound reach margin : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hscale : meshBound ≤ F.scale)
    (P : Finset (Box d)) (reference : Site d) :
    (∑ D ∈ nearbyAssignedBoxes F x 5 reference,
      ∑ q : LocalClassIndex F x R phase reach margin D.lower,
        actualCarrierVector F x P
          (runGeometryCells (localCatalogueFamily F x R phase reach margin hexcl D.lower q).family.assembledBox)
          (F.boxAt x reference)) = finiteRegionCharge P (runGeometryCells (F.boxAt x reference)) := by
  have hcharge (C : HalfOpenLatticeBox d) :
      actualCarrierVector F x P (runGeometryCells C) (F.boxAt x reference) =
        finiteRegionCharge P (runGeometryCells (F.boxAt x reference) ∩ runGeometryCells C) := by
    unfold actualCarrierVector
    rw [actualCarrierFragment_eq_inter F x _ ⟨reference, rfl⟩, Finset.inter_comm]
  trans ∑ D ∈ nearbyAssignedBoxes F x 5 reference,
    ∑ u ∈ ownerRepresentatives F x R phase reach margin (actualOwnerIndexDomain F x R phase D.lower),
      finiteRegionCharge P (representativeCarrierPiece
        (MacroGridFaceMarked (F.boxAt x) R phase reach margin) R phase
        (runGeometryCells (F.boxAt x reference)) u)
  · apply Finset.sum_congr rfl
    intro D _
    have hagg := owner_joint_current_aggregate F x R phase reach margin
      (actualOwnerIndexDomain F x R phase D.lower) (localWitnessBoxes F x R phase reach D.lower)
      hexcl P (runGeometryCells (F.boxAt x reference))
    rw [hagg]
    apply Finset.sum_congr rfl
    intro q _
    have h := congrFun
      ((localCatalogueFamily F x R phase reach margin hexcl D.lower q).family.actualCarrierVector_eq_sum F x P)
      (F.boxAt x reference)
    simpa only [hcharge] using h
  · exact incoming_ownerRepresentative_current F x R phase hexcl hmesh hscale P reference

end ContinuousRectangleTilings
