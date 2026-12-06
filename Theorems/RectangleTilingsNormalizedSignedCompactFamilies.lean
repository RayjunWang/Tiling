import Theorems.RectangleTilingsNormalizedCompactArrayFamilies

/-!
# Actual signed compact sources produce positive normalized families

The inverse components, atomic strata, private core placements and all
literal positive corrections are constructed from the actual source
atlas and joint request colors. All finite count constants precede the
guard, coarse geometry and physical positions.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem exists_normalized_actual_signed_compact_family
    {P : Finset (Box 4)} (hV : VolumeGCDOne P) (hP : TwoAxisCondition P)
    (terminal g0 a : ℕ) (hg0 : 0 < g0) (ht : 0 < terminal) (ha : g0 ≤ a)
    (haM : Nat.ModEq (augmentedRoutingPeriod g0 terminal) a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ augmentedRoutingPeriod g0 terminal) :
    ∃ depth bound collar K : ℕ, a ≤ depth ∧ 0 < collar ∧
      ∀ {nearFactor gap width pitch clearance colors G B0 reach margin : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (p : Site 4)
      (R : Box 4) (code : ℕ) (_hcode : code ∈ actualRunCandidateCodes F R reach margin x p)
      (C : HalfOpenLatticeBox 4) (original : ↥P) (negative : Bool)
      (color : ℕ → ℕ)
      (_hcolorBound : ∀ k ∈ jointPalettePotentialRequests F R reach margin bound (actualCoarseChartBound 4 3) x p,
        color k < colors)
      (_hcolorInj : Set.InjOn color
        (jointPalettePotentialRequests F R reach margin bound (actualCoarseChartBound 4 3) x p : Set ℕ)),
      (F.boxAt x C.lower).lower = p →
      (∀ i, (depth : ℤ) ≤ C.upper i - C.lower i ∧ C.upper i - C.lower i ≤ (width : ℤ)) →
      (∀ i, (original.val i : ℤ) ∣ C.upper i - C.lower i) →
      (∀ i level, level ∈ actualEndpointLevels F x 5 C.lower i →
        (depth : ℤ) ≤ |C.lower i - level| ∧ (depth : ℤ) ≤ |C.upper i - level|) →
      38 ≤ nearFactor → 2 * (collar + a) + width ≤ gap →
      max (width + 2 * collar) (a * augmentedRoutingPeriod g0 terminal) ≤ clearance →
      max (width + 2 * collar) (a * augmentedRoutingPeriod g0 terminal) +
        2 * paletteTubeRadius (3 * colors) pitch clearance ≤ gap →
      ((width + 2 * collar : ℕ) : ℤ) + (augmentedRoutingPeriod g0 terminal : ℤ) + (a : ℤ) ≤ pitch →
      (K : ℤ) * (positiveFacePacketPitch (augmentedRoutingPeriod g0 terminal) a G : ℤ) ≤ pitch →
      width + 2 * collar ≤ B0 → 2 * (a * augmentedRoutingPeriod g0 terminal) ≤ B0 →
      g0 ≤ G → G ≤ clearance → max (width + 2 * collar) (a * augmentedRoutingPeriod g0 terminal) + G ≤ gap →
      paletteTubeRadius (3 * colors) pitch clearance + G ≤ gap →
      ∃ T : RelativeProtectedPacketFamily P (3 : Fin 4) (11 * F.scale)
          (max (width + 2 * collar) (a * augmentedRoutingPeriod g0 terminal)) pitch clearance,
        T.carrierCount ≤ bound * (1 + (8 * (actualCoarseChartBound 4 3)^2) * K) ∧
        (∀ center ∈ T.centers, ∀ i, p i + center i ∈ actualEndpointLevels F x 8 p i) ∧
        (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < 3 * colors ∧ U.internal_margin = G ∧
          ∃ decoration : JointPaletteDecoration bound (actualCoarseChartBound 4 3),
            U.slot = 3 * color (decoratedPaletteCode code decoration) + 1) ∧
        (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
        T.PhysicalDirectional F x p terminal g0 B0 G ∧
        ∀ H, actualCarrierVector F x P (T.positiveRegion.atAnchor p) H =
          signedRunTransfer negative (actualCarrierVector F x P C.finsetCells H) := by
  have hMpos : 0 < augmentedRoutingPeriod g0 terminal := Nat.mul_pos hg0 ht
  have hapos : 0 < a := hg0.trans_le ha
  have haMint : Int.ModEq (augmentedRoutingPeriod g0 terminal : ℤ) (a : ℤ) 1 := by exact_mod_cast haM
  obtain ⟨depth, bound, collar, hdepth, hcollar, reduce⟩ :=
    exists_actualSignedCompactReplacementFamily hV hP (augmentedRoutingPeriod g0 terminal) hMpos hM a hapos haMint
  obtain ⟨K, gen⟩ := hP.exists_normalized_compact_array_family terminal g0 a hg0 ht ha haM hM
  refine ⟨depth, bound, collar, K, hdepth, hcollar, ?_⟩
  intro nf gap width pitch clearance colors G B0 reach margin F x p R code hcode C original negative
    color hcolorBound hcolorInj hanchor hwidth hgrid havoid hfactor hinverse hclear hbudget hroom hpitch
    hB0core hB0run hG hGclear hcut hgap
  obtain ⟨g, ι, S, B, tile, hcard, hboxes, hvector⟩ :=
    reduce nf gap width F x C original (!negative) (by omega) hinverse hwidth hgrid havoid
  have hworkBudget : (width : ℤ) + (collar : ℤ) ≤ gap := by
    have hh : (2 * (collar + a) + width : ℕ) ≤ (gap : ℤ) := by exact_mod_cast hinverse
    push_cast at hh
    omega
  have hcomponentGrid (j : ι) (hj : j ∈ S) (i : Fin 4) :
      ((tile j).val i : ℤ) ∣ (B j).upper i - (B j).lower i := by
    have hh := ((hboxes j hj).2.1 i).2.1
    have he : ((B j).translate (-g)).upper i - ((B j).translate (-g)).lower i =
        (B j).upper i - (B j).lower i := by
      simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply]
      ring
    rw [he] at hh
    exact hh
  have hcomponentNear (j : ι) (hj : j ∈ S) : CoordinateDistLE (5 * F.scale) (B j).lower p := by
    rw [← hanchor]
    exact compactPacketComponent_lower_near_request_anchor F x C (B j) width collar (Nat.cast_nonneg _)
      (fun i => (hwidth i).2) hworkBudget (hboxes j hj).1
  obtain ⟨T, hTcount, hTreal, hTmeta, hTslot, hTphysical, hTvector⟩ :=
    gen F x p R code hcode S B tile hcard color hcolorBound hcolorInj
      (fun j hj => (hboxes j hj).2.2.2.1) hcomponentGrid
      (fun j hj => (hboxes j hj).2.2.1) hcomponentNear
      (fun j hj => (hboxes j hj).2.2.2.2.1)
      (fun j hj => (hboxes j hj).2.2.2.2.2.1)
      (fun j hj => (hboxes j hj).2.2.2.2.2.2)
      hfactor hclear hbudget hroom hpitch (by omega) hB0core hB0run hG hGclear hcut hgap
  refine ⟨T, hTcount, hTreal, hTmeta, hTslot, hTphysical, ?_⟩
  intro H
  rw [hTvector, hvector]
  cases negative <;> simp [signedRunTransfer]

end ContinuousRectangleTilings
