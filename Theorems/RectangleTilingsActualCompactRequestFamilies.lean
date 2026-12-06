import Theorems.RectangleTilingsActualCompactRequestGeometry

/-!
# Each actual signed compact request has a complete positive family

All source geometry, inverse components, placements and correction
packets are derived from the selected actual class and real request code.
The resulting family reads back exactly the finite-key compact target.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem exists_actual_compact_request_family
    {P : Finset (Box 4)} (hV : VolumeGCDOne P) (hP : TwoAxisCondition P)
    (terminal g0 a : ℕ) (hg0 : 0 < g0) (ht : 0 < terminal) (ha : g0 ≤ a)
    (haM : Nat.ModEq (augmentedRoutingPeriod g0 terminal) a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ augmentedRoutingPeriod g0 terminal) :
    ∃ depth bound collar K : ℕ, a ≤ depth ∧ 0 < collar ∧
      ∀ {nearFactor gap width pitch clearance colors G B0 reach margin meshBound base h0 A window N : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap)
      (R : Box 4)
      (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
      (selected : WholeClassSelectorFamily P R (augmentedRoutingPeriod g0 terminal) base h0 A window N)
      (_hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
      (x : FreeBinaryShift 4)
      (r : ChosenCompactRequestIndex (reach := reach) F margin selected x)
      (original : ↥P) (negative : Bool)
      (color : ℕ → ℕ)
      (_hcolorBound : ∀ k ∈ jointPalettePotentialRequests F R reach margin bound (actualCoarseChartBound 4 3) x r.1,
        color k < colors)
      (_hcolorInj : Set.InjOn color
        (jointPalettePotentialRequests F R reach margin bound (actualCoarseChartBound 4 3) x r.1 : Set ℕ)),
      (∀ i, (R i : ℕ) ≤ meshBound) → meshBound ≤ F.scale →
      9 * F.scale ≤ reach → margin ≤ F.scale →
      (∀ i, (original.val i : ℤ) ∣ (R i : ℤ)) →
      depth ≤ h0 → depth ≤ margin → base + augmentedRoutingPeriod g0 terminal + h0 ≤ width →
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
        (∀ center ∈ T.centers, ∀ i, r.1 i + center i ∈ actualEndpointLevels F x 8 r.1 i) ∧
        (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < 3 * colors ∧ U.internal_margin = G ∧
          ∃ decoration : JointPaletteDecoration bound (actualCoarseChartBound 4 3),
            U.slot = 3 * color (decoratedPaletteCode r.2.val decoration) + 1) ∧
        (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
        T.PhysicalDirectional F x r.1 terminal g0 B0 G ∧
        ∀ H, T.positiveRegion.normalizedVector F x r.1 H = compactCodeTarget F selected negative x r.1 r.2.val H := by
  obtain ⟨depth, bound, collar, K, hdepth, hcollar, gen⟩ :=
    exists_normalized_actual_signed_compact_family hV hP terminal g0 a hg0 ht ha haM hM
  refine ⟨depth, bound, collar, K, hdepth, hcollar, ?_⟩
  intro nf gap width pitch clearance colors G B0 reach margin meshBound base h0 A window N
    F R hexcl selected hvalid x r original negative color hcolorBound hcolorInj hmesh hscale hreach
    hmarginScale hAR hpad hmargin hwidth hfactor hinverse hclear hbudget hroom hpitch
    hB0core hB0run hG hGclear hcut hgap
  let c := chosenCompactCoordinates (reach := reach) F margin selected x r
  let cls := compactRequestSelectedClass (reach := reach) F margin selected x r
  have hc := chosenCompactCoordinates_spec (reach := reach) F margin selected x r
  have hs : selected c.sourcePhase c.rank x (r.1 + c.source.lower) = some cls.data := cls.selected_eq
  have hreal : cls.data.IsRealized F margin hexcl x (r.1 + c.source.lower) := by
    have hv := hvalid c.sourcePhase c.rank x (r.1 + c.source.lower)
    rw [hs] at hv
    exact hv.1
  have hcore : c.IsChosenCompactCore (some cls.data) := by
    have h := hc.2
    rw [hs] at h
    exact h
  have hcandidate := (mem_chosenCompactCoreRequests_iff F margin selected x r.1 r.2.val).mp r.2.property |>.1
  let C := runGeometryBox (r.1 + c.source.lower + cls.data.family.origin) cls.data.template.core
  have hgeometry := cls.data.actual_core_geometry F x hexcl (r.1 + c.source.lower) hreal
    hmesh hscale hreach hmarginScale original hAR (hM original.val original.property) hpad hmargin
  have hwidthC : ∀ i, (depth : ℤ) ≤ C.upper i - C.lower i ∧ C.upper i - C.lower i ≤ (width : ℤ) := by
    intro i
    exact ⟨(hgeometry.1 i).1, (hgeometry.1 i).2.trans (by exact_mod_cast hwidth)⟩
  have hanchor : (F.boxAt x C.lower).lower = r.1 :=
    (chosen_compact_core_owner_readback F x margin r.1 (data := cls.data) hcandidate hc.1 hcore).2
  obtain ⟨T, hTcount, hTreal, hTmeta, hTslot, hTphysical, hTvector⟩ :=
    gen F x r.1 R r.2.val hcandidate C original negative color hcolorBound hcolorInj
      hanchor hwidthC hgeometry.2.1 hgeometry.2.2 hfactor hinverse hclear hbudget hroom hpitch
      hB0core hB0run hG hGclear hcut hgap
  refine ⟨T, hTcount, hTreal, hTmeta, hTslot, hTphysical, ?_⟩
  intro H
  change chargeShift P (-r.1) (actualCarrierVector F x P (T.positiveRegion.atAnchor r.1) (H.translate r.1)) = _
  rw [hTvector]
  have hh := normalized_actual_core_eq_compactCodeTarget F selected negative x r.1 r.2.val c cls.data hc.1 hs hcore H
  simpa only [runGeometryCells_eq_finsetCells_palette] using hh

end ContinuousRectangleTilings
