import Theorems.RectangleTilingsActualSourceFamilyBalance

/-!
# Assembly from families representing the actual tagged source current

The literal owner balance is derived from all actual compact and run
requests. Only physical family geometry and its exact source-current
readback remain in this interface; no residual-charge certificate or
independent owner-balance premise is supplied.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

theorem RegulatedFaceFamily.hasContinuousTiling_of_actual_tagged_family
    {nearFactor gap meshBound reach margin M base h0 A window N regionWindow extent colors pitch clearance terminal g0 B0 G L B : ℕ}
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
    (hcoreSize : 3 * F.scale + (base + M + h0) ≤ 11 * F.scale)
    (family : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacketFamily P movie regionWindow extent pitch clearance)
    (hwindow : regionWindow ≤ 11 * F.scale)
    (hreal : ∀ x p U, U ∈ (family x p).packets → ∀ i,
      p i + U.center i ∈ actualEndpointLevels F x 8 p i)
    (hproper : ∀ x p U, U ∈ (family x p).packets → U.kind.IsProper)
    (hslots : ∀ x p U, U ∈ (family x p).packets → ∃ color < colors, U.slot = 3 * color + 1)
    (hindices : ∀ x p q U V, U ∈ (family x p).packets → V ∈ (family x q).packets →
      (p, U) ≠ (q, V) → CoordinateDistLE (24 * F.scale) q p → U.slot ≠ V.slot)
    (hinternal : ∀ x p U, U ∈ (family x p).packets → G ≤ U.internal_margin)
    (hfactor : 40 ≤ nearFactor)
    (hclear : extent + G ≤ clearance) (hguard : G ≤ pitch)
    (hbudget : extent + G + 2 * paletteTubeRadius colors (3 * pitch) clearance ≤ gap)
    (hcanonical : ∀ x p, (family x p).packets.Nonempty → (F.boxAt x p).lower = p)
    (hcount : ∀ x p, (family x p).carrierCount ≤ B)
    (hlocal : ∀ p, IsLocallyConstant (fun x => family x p))
    (hshift : ∀ g x p, family (shiftFree g x) (g + p) = family x p)
    (hphysical : ∀ x p, (family x p).PhysicalDirectional F x p terminal g0 B0 G)
    (hcurrent : ∀ x p H, (family x p).positiveRegion.normalizedVector F x p H =
      taggedActualSourceTarget (reach := reach) F (fun tag : MacroCoefficientCopy palette c => tag.box a b)
        selected margin hM MacroCoefficientCopy.negative x p H)
    (filler : DirectionalFillerAt P terminal movie g0 (actualCoarseChartBound 4 14 * B) B0 G L)
    (hsize : L ≤ gap) : HasContinuousTiling P := by
  have hadmissible := physicalDirectional_owner_packet_fragments F family hwindow hreal hphysical
  have hvector := protected_family_balance_of_actual_tagged_current F palette P a b c hweights hmesh hscale hreach
    hexcl selected hvalid hP hMpos hM hcoreSize family hwindow hcurrent
  exact F.hasContinuousTiling_of_protected_family family hwindow hreal hproper hslots hindices hinternal
    hfactor hclear hguard hbudget hcanonical hcount hlocal hshift hadmissible hvector filler hsize

end ContinuousRectangleTilings
