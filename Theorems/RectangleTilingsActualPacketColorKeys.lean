import Theorems.RectangleTilingsActualPointwiseSourceFamilies

/-!
# Finite private-color keys retaining actual packet metadata

At the source anchor the finite key records precisely the active actual
potential label and its bounded color. This is sufficient to preserve
packet slots under coherent whole-family selection.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Topology Classical

theorem exists_actualSourcePotentialCatalogue
    {I : Type*} [Fintype I] {nearFactor gap reach components : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4) (margin : ℕ)
    (hmesh : ∀ tag j, (boxes tag j : ℕ) ≤ F.scale)
    (hexcl : ∀ x tag phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (boxes tag) phase reach margin)) :
    ∃ codes : Finset ℕ, ∀ x p, actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components ⊆ codes := by
  have ht (tag : I) := exists_jointPalettePotentialCatalogue (components := components)
    (vertices := actualCoarseChartBound 4 3) F (boxes tag) margin (hmesh tag) (fun x phase => hexcl x tag phase)
  choose codes hcodes using ht
  refine ⟨Finset.univ.biUnion (fun tag => (codes tag).image (taggedRunRequestCode (Fintype.equivFin I tag))), ?_⟩
  intro x p k hk
  obtain ⟨tag, _, hk⟩ := Finset.mem_biUnion.mp hk
  obtain ⟨raw, hraw, rfl⟩ := Finset.mem_image.mp hk
  exact Finset.mem_biUnion.mpr ⟨tag, Finset.mem_univ _, Finset.mem_image.mpr ⟨raw, hcodes tag x p hraw, rfl⟩⟩

theorem actualSourcePotentialPacketRequests_isLocallyConstant
    {I : Type*} [Fintype I] {nearFactor gap reach components : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4) (margin : ℕ)
    (hmesh : ∀ tag j, (boxes tag j : ℕ) ≤ F.scale)
    (hexcl : ∀ x tag phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (boxes tag) phase reach margin))
    (p : Site 4) :
    IsLocallyConstant (fun x => actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have ht (tag : I) : ∀ᶠ y in 𝓝 x,
      jointPalettePotentialRequests F (boxes tag) reach margin components (actualCoarseChartBound 4 3) y p =
        jointPalettePotentialRequests F (boxes tag) reach margin components (actualCoarseChartBound 4 3) x p :=
    (jointPalettePotentialRequests_isLocallyConstant F (boxes tag) margin (fun x phase => hexcl x tag phase) (hmesh tag) p).eventually_eq x
  filter_upwards [Filter.eventually_all.mpr ht] with y hy
  unfold actualSourcePotentialPacketRequests
  simp only [hy]

theorem actualSourcePotentialPacketRequests_translate
    {I : Type*} [Fintype I] {nearFactor gap reach components : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4) (margin : ℕ)
    (hmesh : ∀ tag j, (boxes tag j : ℕ) ≤ F.scale)
    (hexcl : ∀ x tag phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (boxes tag) phase reach margin))
    (g : Site 4) (x : FreeBinaryShift 4) (p : Site 4) :
    actualSourcePotentialPacketRequests (reach := reach) F boxes margin (shiftFree g x) (g + p) components =
      actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components := by
  unfold actualSourcePotentialPacketRequests
  simp only [jointPalettePotentialRequests_translate F _ margin (hmesh _) (fun x phase => hexcl x _ phase) g x p]

theorem actualSourcePotentialPacketRequests_canonical
    {I : Type*} [Fintype I] {nearFactor gap reach components : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4) (margin : ℕ)
    (x : FreeBinaryShift 4) (p : Site 4)
    (hne : (actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components).Nonempty) :
    (F.boxAt x p).lower = p := by
  obtain ⟨k, hk⟩ := hne
  obtain ⟨tag, _, htag⟩ := Finset.mem_biUnion.mp hk
  obtain ⟨raw, hraw, _⟩ := Finset.mem_image.mp htag
  exact jointPalettePotentialRequests_canonical F (boxes tag) reach margin x p ⟨raw, hraw⟩

def zeroColorKeyOffset : ↥(latticeCube 4 0) := ⟨0, zero_mem_latticeCube 4 0⟩

structure PacketColorKeyAllowed {P : Finset (Box 4)} {movie : Fin 4} {regionWindow extent pitch clearance : ℕ}
    (B G colors : ℕ) (codes : Finset ℕ) (key : ColoredRequestLocalCode 0 codes colors)
    (T : RelativeProtectedPacketFamily P movie regionWindow extent pitch clearance) : Prop where
  count : T.carrierCount ≤ B
  packet_spec : ∀ U ∈ T.packets, U.kind.IsProper ∧ U.internal_margin = G ∧
    ∃ code : ↥codes, ∃ c : Fin colors, key zeroColorKeyOffset code = some c ∧ U.slot = 3 * c.val + 1
  slots : ∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V

theorem coloredRequestLocalCode_zero_readback
    (requests : FreeBinaryShift 4 → Site 4 → Finset ℕ) (color : FreeBinaryShift 4 → Site 4 → ℕ → ℕ)
    (colors : ℕ) (codes : Finset ℕ)
    (hbound : ∀ x p k, k ∈ requests x p → color x p k < colors)
    (x : FreeBinaryShift 4) (p : Site 4) (code : ↥codes) (c : Fin colors)
    (he : coloredRequestLocalCode requests color 0 colors codes hbound x p zeroColorKeyOffset code = some c) :
    code.val ∈ requests x p ∧ c.val = color x p code.val := by
  have hzero : p + zeroColorKeyOffset.val = p := add_zero p
  by_cases hm : code.val ∈ requests x p
  · simp only [coloredRequestLocalCode, hzero, dif_pos hm] at he
    exact ⟨hm, (congrArg Fin.val (Option.some.inj he)).symm⟩
  · simp only [coloredRequestLocalCode, hzero, dif_neg hm] at he
    cases he

theorem packetColorKeyAllowed_of_actual_metadata
    {P : Finset (Box 4)} {movie : Fin 4} {regionWindow extent pitch clearance B G colors : ℕ}
    (T : RelativeProtectedPacketFamily P movie regionWindow extent pitch clearance)
    (requests : FreeBinaryShift 4 → Site 4 → Finset ℕ) (color : FreeBinaryShift 4 → Site 4 → ℕ → ℕ)
    (codes : Finset ℕ) (hcodes : ∀ x p, requests x p ⊆ codes)
    (hbound : ∀ x p k, k ∈ requests x p → color x p k < colors)
    (x : FreeBinaryShift 4) (p : Site 4) (hcount : T.carrierCount ≤ B)
    (hmeta : ∀ U ∈ T.packets, U.kind.IsProper ∧ U.internal_margin = G ∧
      ∃ k ∈ requests x p, U.slot = 3 * color x p k + 1)
    (hslots : ∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) :
    PacketColorKeyAllowed B G colors codes (coloredRequestLocalCode requests color 0 colors codes hbound x p) T := by
  refine ⟨hcount, ?_, hslots⟩
  intro U hU
  obtain ⟨hp, hg, k, hk, hs⟩ := hmeta U hU
  refine ⟨hp, hg, ⟨k, hcodes x p hk⟩, ⟨color x p k, hbound x p k hk⟩, ?_, hs⟩
  simp only [coloredRequestLocalCode, zeroColorKeyOffset, add_zero, dif_pos hk]

theorem PacketColorKeyAllowed.actual_metadata
    {P : Finset (Box 4)} {movie : Fin 4} {regionWindow extent pitch clearance B G colors : ℕ}
    (T : RelativeProtectedPacketFamily P movie regionWindow extent pitch clearance)
    (requests : FreeBinaryShift 4 → Site 4 → Finset ℕ) (color : FreeBinaryShift 4 → Site 4 → ℕ → ℕ)
    (codes : Finset ℕ) (hbound : ∀ x p k, k ∈ requests x p → color x p k < colors)
    (x : FreeBinaryShift 4) (p : Site 4)
    (hallowed : PacketColorKeyAllowed B G colors codes (coloredRequestLocalCode requests color 0 colors codes hbound x p) T) :
    ∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < 3 * colors ∧ U.internal_margin = G ∧
      ∃ code ∈ requests x p, U.slot = 3 * color x p code + 1 := by
  intro U hU
  obtain ⟨hp, hg, code, c, hv, hs⟩ := hallowed.packet_spec U hU
  obtain ⟨hm, hc⟩ := coloredRequestLocalCode_zero_readback requests color colors codes hbound x p code c hv
  refine ⟨hp, by have h := c.isLt; omega, hg, code.val, hm, ?_⟩
  rw [hs, hc]

end ContinuousRectangleTilings
