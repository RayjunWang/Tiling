import Theorems.RectangleTilingsActualTaggedFamilyAssembly

/-!
# Positive normalized compact arrays from actual joint private colors

Private compact placements, all literal signed correction routes and
their positive packets are constructed here. Their union retains the
complete original array vector and genuine terminal directional holes.
The packet count is fixed before the guard and regulated geometry.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem TwoAxisCondition.exists_normalized_compact_array_family
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (terminal g0 a : ℕ)
    (hg0 : 0 < g0) (ht : 0 < terminal) (ha : g0 ≤ a)
    (haM : Nat.ModEq (augmentedRoutingPeriod g0 terminal) a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ augmentedRoutingPeriod g0 terminal) :
    ∃ K : ℕ, ∀ {nearFactor gap extent pitch clearance colors G B0 bound reach margin : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (p : Site 4)
      (R : Box 4) (code : ℕ) (_hcode : code ∈ actualRunCandidateCodes F R reach margin x p)
      {ι : Type} (S : Finset ι) (B : ι → HalfOpenLatticeBox 4) (tile : ι → ↥P)
      (_hcard : S.card ≤ bound)
      (color : ℕ → ℕ)
      (_hcolorBound : ∀ k ∈ jointPalettePotentialRequests F R reach margin bound (actualCoarseChartBound 4 3) x p,
        color k < colors)
      (_hcolorInj : Set.InjOn color
        (jointPalettePotentialRequests F R reach margin bound (actualCoarseChartBound 4 3) x p : Set ℕ)),
      (∀ j ∈ S, ∀ i, (a : ℤ) ≤ (B j).upper i - (B j).lower i ∧
        (B j).upper i - (B j).lower i ≤ (extent : ℤ)) →
      (∀ j ∈ S, ∀ i, ((tile j).val i : ℤ) ∣ (B j).upper i - (B j).lower i) →
      (∀ j ∈ S, (actualCoreCuts F x (B j)).card ≤ 3) →
      (∀ j ∈ S, CoordinateDistLE (5 * F.scale) (B j).lower p) →
      (∀ j ∈ S, ∀ i level, level ∈ actualEndpointLevels F x 3 (B j).lower i →
        ((B j).lower i = level ∨ (a : ℤ) ≤ |(B j).lower i - level|) ∧
          ((B j).upper i = level ∨ (a : ℤ) ≤ |(B j).upper i - level|)) →
      (∀ j ∈ S, FiniteRegionTiling P (B j).finsetCells) →
      (∀ j ∈ S, ∃ T : ActualAtomicStratum F x (B j) (actualCoreCuts F x (B j)),
        BoxEndpointsPadded (B j) T.box (a : ℤ)) →
      38 ≤ nearFactor → max extent (a * augmentedRoutingPeriod g0 terminal) ≤ clearance →
      max extent (a * augmentedRoutingPeriod g0 terminal) + 2 * paletteTubeRadius (3 * colors) pitch clearance ≤ gap →
      (extent : ℤ) + (augmentedRoutingPeriod g0 terminal : ℤ) + (a : ℤ) ≤ pitch →
      (K : ℤ) * (positiveFacePacketPitch (augmentedRoutingPeriod g0 terminal) a G : ℤ) ≤ pitch →
      a ≤ gap → extent ≤ B0 → 2 * (a * augmentedRoutingPeriod g0 terminal) ≤ B0 →
      g0 ≤ G → G ≤ clearance → max extent (a * augmentedRoutingPeriod g0 terminal) + G ≤ gap →
      paletteTubeRadius (3 * colors) pitch clearance + G ≤ gap →
      ∃ T : RelativeProtectedPacketFamily P (3 : Fin 4) (11 * F.scale)
          (max extent (a * augmentedRoutingPeriod g0 terminal)) pitch clearance,
        T.carrierCount ≤ bound * (1 + (8 * (actualCoarseChartBound 4 3)^2) * K) ∧
        (∀ center ∈ T.centers, ∀ i, p i + center i ∈ actualEndpointLevels F x 8 p i) ∧
        (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < 3 * colors ∧ U.internal_margin = G ∧
          ∃ decoration : JointPaletteDecoration bound (actualCoarseChartBound 4 3),
            U.slot = 3 * color (decoratedPaletteCode code decoration) + 1) ∧
        (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
        T.PhysicalDirectional F x p terminal g0 B0 G ∧
        ∀ H, actualCarrierVector F x P (T.positiveRegion.atAnchor p) H =
          ∑ j ∈ S, actualCarrierVector F x P (B j).finsetCells H := by
  obtain ⟨K, gen⟩ := hP.exists_normalized_compact_component_family terminal g0 a hg0 ht ha haM hM
  refine ⟨K, ?_⟩
  intro nf gap extent pitch clearance colors G B0 bound reach margin F x p R code hcode ι S B tile hcard
    color hcolorBound hcolorInj hwidth hgrid hcuts hnear havoid hTile hstratum hfactor hclear hbudget
    hroom hpitch hagap hB0core hB0run hG hGclear hcut hgap
  let requests := jointPalettePotentialRequests F R reach margin bound (actualCoarseChartBound 4 3) x p
  let coreCode := fun j : ↥S => decoratedPaletteCode code
    (Sum.inl (finiteSupportIndex S bound hcard j) : JointPaletteDecoration bound (actualCoarseChartBound 4 3))
  have hcoreMem (j : ↥S) : coreCode j ∈ requests :=
    mem_jointPalettePotentialRequests F R reach margin x p hcode _
  let coreSlot := fun j : ↥S => privateSlotForRequest requests color colors hcolorBound ⟨coreCode j, hcoreMem j⟩
  have hMpos : 0 < augmentedRoutingPeriod g0 terminal := Nat.mul_pos hg0 ht
  have hapos : 0 < a := hg0.trans_le ha
  have haclear : a ≤ clearance := by
    have hMb : 1 ≤ augmentedRoutingPeriod g0 terminal := hMpos
    have hh := (le_max_right extent (a * augmentedRoutingPeriod g0 terminal)).trans hclear
    nlinarith
  have hroombudget : 2 * clearance + (3 * colors) * pitch ≤ gap := by
    have hb := hbudget
    unfold paletteTubeRadius at hb
    omega
  obtain ⟨C, _⟩ := exists_actual_private_compact_family F x S B coreSlot (by omega) hMpos
    (fun j hj i => (hwidth j hj i).2) (fun j hj i => (hwidth j hj i).1) havoid hTile hstratum
    hroombudget haclear hroom
  have hpos (j : ι) (hj : j ∈ S) (i : Fin 4) : (B j).lower i < (B j).upper i := by
    have hh := (hwidth j hj i).1
    have haZ : (0 : ℤ) < a := by exact_mod_cast hapos
    omega
  let fullSlot := actualCompactFamilyPacketPrivateSlot S B (fun j => (coreSlot j).val) C bound hcard hpos
    p hcode color colors hcolorBound
  have hfullInj : Function.Injective fullSlot :=
    actualCompactFamilyPacketPrivateSlot_injective S B (fun j => (coreSlot j).val) C bound hcard hpos
      p hcode color colors hcolorBound hcolorInj
  have hfullCore (j : ↥S) : fullSlot (Sum.inl j) = coreSlot j := rfl
  let correctionSlot (j : ↥S) (r : ActualCompactCorrectionRequest (C j)) : Fin (3 * colors) :=
    fullSlot (Sum.inr ⟨j, r⟩)
  have hcorrectionInj (j : ↥S) : Function.Injective (correctionSlot j) := by
    intro r s he
    have hh := hfullInj he
    exact (Sigma.mk.inj_iff.mp (Sum.inr.inj hh)).2.eq
  have hcoreNe (j : ↥S) (r : ActualCompactCorrectionRequest (C j)) :
      (coreSlot j).val ≠ (correctionSlot j r).val := by
    intro he
    have hh : fullSlot (Sum.inl j) = fullSlot (Sum.inr ⟨j, r⟩) := by
      rw [hfullCore]
      exact Fin.ext he
    have bad := hfullInj hh
    cases bad
  have hcomponent (j : ↥S) : ∃ T : RelativeProtectedPacketFamily P (3 : Fin 4) (11 * F.scale)
      (max extent (a * augmentedRoutingPeriod g0 terminal)) pitch clearance,
      T.carrierCount ≤ 1 + (8 * (actualCoarseChartBound 4 3)^2) * K ∧
      (∀ center ∈ T.centers, ∀ i, p i + center i ∈ actualEndpointLevels F x 8 p i) ∧
      (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < 3 * colors ∧ U.internal_margin = G ∧
        (U.slot = (coreSlot j).val ∨ ∃ r, U.slot = (correctionSlot j r).val)) ∧
      (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
      T.PhysicalDirectional F x p terminal g0 B0 G ∧
      ∀ H, actualCarrierVector F x P (T.positiveRegion.atAnchor p) H = actualCarrierVector F x P (runGeometryCells (B j.val)) H :=
    gen F x (B j.val) (C j) (tile j.val) (correctionSlot j) 3 p (hpos j.val j.property) (hgrid j.val j.property)
      (hnear j.val j.property) (hcuts j.val j.property) (coreSlot j).isLt (hcorrectionInj j) (hcoreNe j)
      hfactor hclear hbudget hpitch ha hagap hB0core hB0run hG hGclear hcut hgap
  choose family hcount hreal hmeta hlocalSlot hdirectional hvector using hcomponent
  let component : ActualCompactFamilyPacketIndex S B (fun j => (coreSlot j).val) C → ↥S :=
    Sum.elim id Sigma.fst
  have hprovenance (j : ↥S) (U) (hU : U ∈ (family j).packets) :
      ∃ r : ActualCompactFamilyPacketIndex S B (fun j => (coreSlot j).val) C,
        component r = j ∧ U.slot = (fullSlot r).val := by
    rcases (hmeta j U hU).2.2.2 with h | ⟨r, h⟩
    · exact ⟨Sum.inl j, rfl, by rw [hfullCore]; exact h⟩
    · exact ⟨Sum.inr ⟨j, r⟩, rfl, h⟩
  have hcross (j k : ↥S) (hne : j ≠ k) (U) (hU : U ∈ (family j).packets)
      (V) (hV : V ∈ (family k).packets) : U.slot ≠ V.slot := by
    intro he
    obtain ⟨r, hr, hUr⟩ := hprovenance j U hU
    obtain ⟨s, hs, hVs⟩ := hprovenance k V hV
    have heq : fullSlot r = fullSlot s := Fin.ext (hUr.symm.trans (he.trans hVs))
    exact hne (hr.symm.trans ((congrArg component (hfullInj heq)).trans hs))
  obtain ⟨T, hTcount, hTreal, hTmeta, hTslot, hTsource, hTdirectional, hTvector⟩ :=
    exists_actual_merged_protected_family F x p Finset.univ family le_rfl
      (fun j _ => hreal j) (fun j _ U hU => ⟨(hmeta j U hU).1, (hmeta j U hU).2.1, (hmeta j U hU).2.2.1⟩)
      (fun j _ k _ hne U hU V hV => hcross j k hne U hU V hV)
      (fun j _ => hlocalSlot j) hfactor hclear hbudget
      (by simpa only [Finset.card_univ, Fintype.card_coe] using hcard)
      (fun j _ => hcount j) (fun j _ => hdirectional j)
  refine ⟨T, hTcount, hTreal, ?_, hTslot, hTdirectional, ?_⟩
  · intro U hU
    obtain ⟨j, _, hj⟩ := hTsource U hU
    obtain ⟨r, _, hr⟩ := hprovenance j U hj
    refine ⟨(hTmeta U hU).1, (hTmeta U hU).2.1, (hTmeta U hU).2.2, ?_⟩
    refine ⟨actualCompactFamilyPacketDecoration S B (fun j => (coreSlot j).val) C bound hcard hpos r, ?_⟩
    exact hr
  · intro H
    rw [hTvector]
    simp_rw [hvector, runGeometryCells_eq_finsetCells_palette]
    exact Finset.sum_coe_sort S (fun j => actualCarrierVector F x P (B j).finsetCells H)

end ContinuousRectangleTilings
