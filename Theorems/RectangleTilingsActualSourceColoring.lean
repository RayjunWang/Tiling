import Theorems.RectangleTilingsActualCoherentFamilySelection

/-!
# Actual private source colors with a uniform pre-geometry palette

The numerical palette depends only on finite macroboxes, the fixed
source reach factor and the compact component bound. The actual colors
are constructed continuously and equivariantly on regulated geometry.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

def actualSourcePotentialLoad {I : Type*} [Fintype I] (boxes : I → Box 4) (A components : ℕ) : ℕ :=
  ∑ tag, volume (boxes tag) * incomingRunTransferLoadBound 4 A *
    (components + 1 + 8 * components * (actualCoarseChartBound 4 3)^2)

def actualSourceColorBound {I : Type*} [Fintype I] (boxes : I → Box 4) (A components : ℕ) : ℕ :=
  50^4 * (actualCoarseChartBound 4 1 * actualSourcePotentialLoad boxes A components)

theorem actualSourcePotentialPacketRequests_card_le
    {I : Type*} [Fintype I] {nearFactor gap reach A components : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4) (margin : ℕ)
    (hmesh : ∀ tag j, (boxes tag j : ℕ) ≤ F.scale) (hreach : reach ≤ A * F.scale)
    (x : FreeBinaryShift 4) (p : Site 4) :
    (actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components).card ≤
      actualSourcePotentialLoad boxes A components := by
  unfold actualSourcePotentialPacketRequests actualSourcePotentialLoad
  calc
    _ ≤ ∑ tag : I, ((jointPalettePotentialRequests F (boxes tag) reach margin components
        (actualCoarseChartBound 4 3) x p).image (taggedRunRequestCode (Fintype.equivFin I tag))).card := Finset.card_biUnion_le
    _ ≤ ∑ tag : I, (jointPalettePotentialRequests F (boxes tag) reach margin components (actualCoarseChartBound 4 3) x p).card :=
      Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ ≤ _ := Finset.sum_le_sum (fun tag _ => jointPalettePotentialRequests_card_le F (boxes tag) reach margin
      (hmesh tag) hreach x p)

theorem exists_continuous_actual_source_packet_coloring
    {I : Type*} [Fintype I] {nearFactor gap reach A components : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4) (margin : ℕ)
    (hmesh : ∀ tag j, (boxes tag j : ℕ) ≤ F.scale) (hreach : reach ≤ A * F.scale)
    (hexcl : ∀ x tag phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (boxes tag) phase reach margin)) :
    ∃ color : FreeBinaryShift 4 → Site 4 → ℕ → ℕ,
      (∀ p k, IsLocallyConstant (fun x => color x p k)) ∧
      (∀ g x p k, color (shiftFree g x) (g + p) k = color x p k) ∧
      (∀ x p k, k ∈ actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components →
        color x p k < actualSourceColorBound boxes A components) ∧
      ∀ x p q k l,
        k ∈ actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components →
        l ∈ actualSourcePotentialPacketRequests (reach := reach) F boxes margin x q components →
        (p, k) ≠ (q, l) → CoordinateDistLE (24 * F.scale) q p → color x p k ≠ color x q l := by
  obtain ⟨color, hl, hs, hb, hp⟩ := exists_continuous_actual_owner_slot_coloring F 24 25
    (actualSourcePotentialLoad boxes A components) (by decide)
    (fun x p => actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components)
    (actualSourcePotentialPacketRequests_isLocallyConstant F boxes margin hmesh hexcl)
    (actualSourcePotentialPacketRequests_translate F boxes margin hmesh hexcl)
    (actualSourcePotentialPacketRequests_canonical F boxes margin)
    (actualSourcePotentialPacketRequests_card_le F boxes margin hmesh hreach)
  refine ⟨color, hl, hs, hb, ?_⟩
  intro x p q k l hk hl hn hnear
  exact hp x p q k l hk hl hnear.symm hn

end ContinuousRectangleTilings
