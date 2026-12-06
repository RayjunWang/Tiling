import Theorems.RectangleTilingsProtectedFamilyGuards

/-!
# Continuous assembly from actual selected positive families

The hypotheses refer to the actual relative packet family: endpoint
incidence, sparse private indices, per-source count, literal directional
owner fragments, and the complete source vector. Finite owner windows,
medium hole separation, residual certificates, the prescribed positive
tiling, and continuity of the final tiling are conclusions of the proof.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

theorem RegulatedFaceFamily.hasContinuousTiling_of_protected_family
    {nearFactor gap A R window extent colors pitch clearance M g0 B0 G L B : ℕ}
    {P : Finset (Box 4)} {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (family : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacketFamily P movie window extent pitch clearance)
    (hwindow : window ≤ R * F.scale)
    (hreal : ∀ x p U, U ∈ (family x p).packets → ∀ i,
      p i + U.center i ∈ actualEndpointLevels F x A p i)
    (hproper : ∀ x p U, U ∈ (family x p).packets → U.kind.IsProper)
    (hslots : ∀ x p U, U ∈ (family x p).packets → ∃ c < colors, U.slot = 3 * c + 1)
    (hindices : ∀ x p q U V, U ∈ (family x p).packets → V ∈ (family x q).packets →
      (p, U) ≠ (q, V) → CoordinateDistLE ((2 * (R + 1)) * F.scale) q p → U.slot ≠ V.slot)
    (hinternal : ∀ x p U, U ∈ (family x p).packets → G ≤ U.internal_margin)
    (hfactor : 2 * A + 2 * (R + 1) ≤ nearFactor)
    (hclear : extent + G ≤ clearance) (hguard : G ≤ pitch)
    (hbudget : extent + G + 2 * paletteTubeRadius colors (3 * pitch) clearance ≤ gap)
    (hcanonical : ∀ x p, (family x p).packets.Nonempty → (F.boxAt x p).lower = p)
    (hcount : ∀ x p, (family x p).carrierCount ≤ B)
    (hl : ∀ p, IsLocallyConstant (fun x => family x p))
    (hs : ∀ g x p, family (shiftFree g x) (g + p) = family x p)
    (hadmissible : ∀ x owner, ∀ r ∈ activePacketOwnerFragments
        (positiveFamilyOwnerPacket F family hwindow hreal x owner) owner,
      DirectionalHoleAdmissible (F.boxAt x owner)
        (packetOwnerFragment (positiveFamilyOwnerPacket F family hwindow hreal x owner) owner r)
        movie M g0 B0 G (r.1.2.val.hole_kind r.2))
    (hvector : ∀ x owner, (∑ p ∈ positiveFamilyOwnerSources F family R x owner,
      actualCarrierVector F x P ((family x p).positiveRegion.atAnchor p) (F.boxAt x owner)) =
        finiteRegionCharge P (F.boxAt x owner).finsetCells)
    (filler : DirectionalFillerAt P M movie g0 (actualCoarseChartBound 4 (R + 3) * B) B0 G L)
    (hsize : L ≤ gap) : HasContinuousTiling P := by
  obtain ⟨prescribed, hclosure, hlocal, hshift, hnone⟩ :=
    exists_protected_family_overlay_assignment F family hwindow hreal hproper hslots
      (fun x p q U V hU hV hpq hnear => hindices x p q U V hU hV
        (fun he => hpq (congrArg Prod.fst he)) hnear)
      hfactor hclear hguard hbudget hl hs
  have certificates (x : FreeBinaryShift 4) (owner : Site 4) :
      DirectionalResidualCertificate P M movie g0 (actualCoarseChartBound 4 (R + 3) * B) B0 G
        ((F.boxAt x owner).translate (-(F.boxAt x owner).lower)) (F.residualCells prescribed x owner) := by
    have hsep := protected_family_owner_fragments_separated F family hwindow hreal hproper hslots
      hindices hinternal hfactor hclear hguard hbudget x owner
    let certificate := (exists_directionalResidualCertificate_of_protected_family F family
      hwindow hreal hcanonical hcount x owner (hadmissible x owner) hsep (hvector x owner)).some
    have ht := certificate.translate (-(F.boxAt x owner).lower)
    rw [positiveFamilyOwnerUnion_residualCells F family hwindow prescribed hnone x owner]
    exact ht
  exact F.hasContinuousTiling_of_directionalResidualCertificates prescribed hclosure
    (fun x u => (hlocal u).eventually_eq x) hshift certificates filler hsize

end ContinuousRectangleTilings
