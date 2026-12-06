import Theorems.RectangleTilingsActualJointRequestFamilies

/-!
# Simultaneous positive union of all actual tagged source requests

The actual joint color field separates packet slots from different
compact/run requests and outer coefficient copies. Their family union
has the complete tagged source target and the proved uniform count.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem exists_actual_joint_source_family
    {I : Type*} [Fintype I] {nearFactor gap reach M base h0 A window N components extent pitch clearance colors terminal g0 B0 G perRequest : ℕ}
    {P : Finset (Box 4)}
    (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4) (margin : ℕ)
    (selected : ∀ tag, WholeClassSelectorFamily P (boxes tag) M base h0 A window N)
    (x : FreeBinaryShift 4) (p : Site 4)
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : I → Bool)
    (hmesh : ∀ tag j, (boxes tag j : ℕ) ≤ F.scale) (hreach : reach ≤ A * F.scale)
    (color : ℕ → ℕ)
    (hcolorInj : Set.InjOn color
      (actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components : Set ℕ))
    (hfactor : 38 ≤ nearFactor) (hclear : extent ≤ clearance)
    (hbudget : extent + 2 * paletteTubeRadius (3 * colors) pitch clearance ≤ gap)
    (hexists : ∀ j : ActualSourceRequestIndex (reach := reach) F boxes margin selected x p,
      ∃ T : RelativeProtectedPacketFamily P (3 : Fin 4) (11 * F.scale) extent pitch clearance,
        T.carrierCount ≤ perRequest ∧
        (∀ center ∈ T.centers, ∀ i, p i + center i ∈ actualEndpointLevels F x 8 p i) ∧
        (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < 3 * colors ∧ U.internal_margin = G ∧
          ∃ decoration : JointPaletteDecoration components (actualCoarseChartBound 4 3),
            U.slot = 3 * color (actualSourcePacketRequestCode F boxes margin selected x p j decoration) + 1) ∧
        (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
        T.PhysicalDirectional F x p terminal g0 B0 G ∧
        ∀ H, T.positiveRegion.normalizedVector F x p H = actualSourceRequestTarget F boxes margin selected x p hM negative j H) :
    ∃ T : RelativeProtectedPacketFamily P (3 : Fin 4) (11 * F.scale) extent pitch clearance,
      T.carrierCount ≤ (2 * (∑ tag, volume (boxes tag) * incomingRunTransferLoadBound 4 A)) * perRequest ∧
      (∀ center ∈ T.centers, ∀ i, p i + center i ∈ actualEndpointLevels F x 8 p i) ∧
      (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < 3 * colors ∧ U.internal_margin = G ∧
        ∃ code ∈ actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components,
          U.slot = 3 * color code + 1) ∧
      (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
      (T.packets.Nonempty → (F.boxAt x p).lower = p) ∧
      T.PhysicalDirectional F x p terminal g0 B0 G ∧
      ∀ H, T.positiveRegion.normalizedVector F x p H =
        taggedActualSourceTarget (reach := reach) F boxes selected margin hM negative x p H := by
  choose family hcount hreal hmeta hlocalSlot hdirectional hcurrent using hexists
  have hcross (j k : ActualSourceRequestIndex (reach := reach) F boxes margin selected x p)
      (hne : j ≠ k) (U) (hU : U ∈ (family j).packets) (V) (hV : V ∈ (family k).packets) : U.slot ≠ V.slot := by
    intro he
    obtain ⟨d, hd⟩ := (hmeta j U hU).2.2.2
    obtain ⟨e, he'⟩ := (hmeta k V hV).2.2.2
    have hc : color (actualSourcePacketRequestCode F boxes margin selected x p j d) =
        color (actualSourcePacketRequestCode F boxes margin selected x p k e) := by omega
    have hcode := hcolorInj (actualSourcePacketRequestCode_mem F boxes margin selected x p j d)
      (actualSourcePacketRequestCode_mem F boxes margin selected x p k e) hc
    have hjk : (j, d) = (k, e) := actualSourcePacketRequestCode_injective F boxes margin selected x p hcode
    exact hne (congrArg Prod.fst hjk)
  obtain ⟨T, hTcount, hTreal, hTmeta, hTslot, hTsource, hTphysical, hTvector⟩ :=
    exists_actual_merged_protected_family F x p Finset.univ family le_rfl
      (fun j _ => hreal j)
      (fun j _ U hU => ⟨(hmeta j U hU).1, (hmeta j U hU).2.1, (hmeta j U hU).2.2.1⟩)
      (fun j _ k _ hne U hU V hV => hcross j k hne U hU V hV)
      (fun j _ => hlocalSlot j) hfactor hclear hbudget
      (by simpa only [Finset.card_univ] using actualSourceRequestIndex_card_le F boxes margin selected x p hmesh hreach)
      (fun j _ => hcount j) (fun j _ => hdirectional j)
  refine ⟨T, hTcount, hTreal, ?_, hTslot, ?_, hTphysical, ?_⟩
  · intro U hU
    obtain ⟨j, _, hj⟩ := hTsource U hU
    obtain ⟨decoration, hd⟩ := (hmeta j U hj).2.2.2
    refine ⟨(hTmeta U hU).1, (hTmeta U hU).2.1, (hTmeta U hU).2.2, ?_⟩
    exact ⟨_, actualSourcePacketRequestCode_mem F boxes margin selected x p j decoration, hd⟩
  · rintro ⟨U, hU⟩
    obtain ⟨j, _, _⟩ := hTsource U hU
    exact actualRunCandidateCodes_canonical F _ margin x p
      ⟨_, actualSourceRequest_candidate_mem F boxes margin selected x p j⟩
  · intro H
    change chargeShift P (-p) (actualCarrierVector F x P (T.positiveRegion.atAnchor p) (H.translate p)) = _
    rw [hTvector]
    simp only [map_sum]
    change (∑ j : ActualSourceRequestIndex (reach := reach) F boxes margin selected x p,
      (family j).positiveRegion.normalizedVector F x p H) = _
    simp_rw [hcurrent]
    exact sum_actualSourceRequestTarget F boxes margin selected x p hM negative H

end ContinuousRectangleTilings
