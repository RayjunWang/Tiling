import Theorems.RectangleTilingsActualPacketColorKeys

/-!
# Continuous equivariant selection preserving actual private packet slots

The complete tuple key determines the actual source current. A finite
actual label/color key determines every retained private slot. Selecting
the entire positive family together preserves all geometry, count and
charge conditions, and actual proper coloring gives global separation.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

theorem exists_actual_coherent_source_family
    {I : Type*} [Fintype I]
    {nearFactor gap reach margin M base h0 A window N components extent pitch clearance colors terminal g0 B0 G B L : ℕ}
    {P : Finset (Box 4)}
    (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4)
    (hexcl : ∀ x tag phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (boxes tag) phase reach margin))
    (selected : ∀ tag, WholeClassSelectorFamily P (boxes tag) M base h0 A window N)
    (hlocal : ∀ tag phase rank p, IsLocallyConstant (fun x => selected tag phase rank x p))
    (hshift : ∀ tag phase rank g x p, selected tag phase rank (shiftFree g x) (g + p) = selected tag phase rank x p)
    (codes : I → Finset ℕ)
    (catalogue : ∀ tag, Finset (Option (WholeClassRunTuple P (boxes tag) M base h0 A window N)))
    (hlookupBound : ∀ tag x p code, code ∈ codes tag → wholeClassLookupValue (selected tag) x p code ∈ catalogue tag)
    (hcandidate : ∀ tag x p, actualRunCandidateCodes F (boxes tag) reach margin x p ⊆ codes tag)
    (hmesh : ∀ tag j, (boxes tag j : ℕ) ≤ F.scale)
    (hL : reach + 12 * F.scale ≤ L) (hcore : 3 * F.scale + (base + M + h0) ≤ L)
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : I → Bool)
    (color : FreeBinaryShift 4 → Site 4 → ℕ → ℕ)
    (hcolorBound : ∀ x p k, k ∈ actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components → color x p k < colors)
    (hcolorLocal : ∀ p k, IsLocallyConstant (fun x => color x p k))
    (hcolorShift : ∀ g x p k, color (shiftFree g x) (g + p) k = color x p k)
    (hcolorProper : ∀ x p q k l,
      k ∈ actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components →
      l ∈ actualSourcePotentialPacketRequests (reach := reach) F boxes margin x q components →
      (p, k) ≠ (q, l) → CoordinateDistLE (24 * F.scale) q p → color x p k ≠ color x q l)
    (hpointwise : ∀ x p, ∃ T : RelativeProtectedPacketFamily P (3 : Fin 4) (11 * F.scale) extent pitch clearance,
      T.carrierCount ≤ B ∧
      (∀ center ∈ T.centers, ∀ i, p i + center i ∈ actualEndpointLevels F x 8 p i) ∧
      (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < 3 * colors ∧ U.internal_margin = G ∧
        ∃ code ∈ actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components,
          U.slot = 3 * color x p code + 1) ∧
      (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
      T.PhysicalDirectional F x p terminal g0 B0 G ∧
      ∀ H, T.positiveRegion.normalizedVector F x p H = taggedActualSourceTarget (reach := reach) F boxes selected margin hM negative x p H) :
    ∃ family : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacketFamily P (3 : Fin 4) (11 * F.scale) extent pitch clearance,
      (∀ x p, (family x p).carrierCount ≤ B) ∧
      (∀ x p center, center ∈ (family x p).centers → ∀ i, p i + center i ∈ actualEndpointLevels F x 8 p i) ∧
      (∀ x p U, U ∈ (family x p).packets → U.kind.IsProper ∧ U.slot < 3 * colors ∧ U.internal_margin = G ∧
        ∃ code ∈ actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components,
          U.slot = 3 * color x p code + 1) ∧
      (∀ x p U, U ∈ (family x p).packets → ∀ V ∈ (family x p).packets, U.slot = V.slot → U = V) ∧
      (∀ x p, (family x p).packets.Nonempty → (F.boxAt x p).lower = p) ∧
      (∀ x p, (family x p).PhysicalDirectional F x p terminal g0 B0 G) ∧
      (∀ x p H, (family x p).positiveRegion.normalizedVector F x p H = taggedActualSourceTarget (reach := reach) F boxes selected margin hM negative x p H) ∧
      (∀ p, IsLocallyConstant (fun x => family x p)) ∧
      (∀ g x p, family (shiftFree g x) (g + p) = family x p) ∧
      (∀ x p q U V, U ∈ (family x p).packets → V ∈ (family x q).packets →
        (p, U) ≠ (q, V) → CoordinateDistLE (24 * F.scale) q p → U.slot ≠ V.slot) ∧
      ∃ S : Finset (RelativeProtectedPacketFamily P (3 : Fin 4) (11 * F.scale) extent pitch clearance),
        ∀ x p, family x p ∈ S := by
  let requests := fun x p => actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components
  obtain ⟨packetCodes, hpacketCodes⟩ := exists_actualSourcePotentialCatalogue (components := components) F boxes margin hmesh hexcl
  let extra := coloredRequestLocalCode requests color 0 colors packetCodes hcolorBound
  have hrLocal (p : Site 4) : IsLocallyConstant (fun x => requests x p) :=
    actualSourcePotentialPacketRequests_isLocallyConstant F boxes margin hmesh hexcl p
  have hrShift (g : Site 4) (x : FreeBinaryShift 4) (p : Site 4) : requests (shiftFree g x) (g + p) = requests x p :=
    actualSourcePotentialPacketRequests_translate F boxes margin hmesh hexcl g x p
  have heLocal (p : Site 4) : IsLocallyConstant (fun x => extra x p) :=
    coloredRequestLocalCode_isLocallyConstant requests color 0 colors packetCodes hcolorBound hrLocal hcolorLocal p
  have heShift (g : Site 4) (x : FreeBinaryShift 4) (p : Site 4) : extra (shiftFree g x) (g + p) = extra x p :=
    coloredRequestLocalCode_translate requests color 0 colors packetCodes hcolorBound hrShift hcolorShift g x p
  let Allowed := fun key : ActualSourceCurrentKey F boxes codes catalogue L × ColoredRequestLocalCode 0 packetCodes colors =>
    fun T : RelativeProtectedPacketFamily P (3 : Fin 4) (11 * F.scale) extent pitch clearance =>
      PacketColorKeyAllowed B G colors packetCodes key.2 T
  have hpoint (x : FreeBinaryShift 4) (p : Site 4) : ∃ T,
      Allowed (actualSourceCurrentKey F boxes selected codes catalogue hlookupBound L x p, extra x p) T ∧
      (∀ center ∈ T.centers, ∀ i, p i + center i ∈ actualEndpointLevels F x 8 p i) ∧
      T.PhysicalDirectional F x p terminal g0 B0 G ∧
      ∀ H, T.positiveRegion.normalizedVector F x p H = taggedActualSourceTarget (reach := reach) F boxes selected margin hM negative x p H := by
    obtain ⟨T, hc, hr, hm, hs, hd, hv⟩ := hpointwise x p
    refine ⟨T, ?_, hr, hd, hv⟩
    exact packetColorKeyAllowed_of_actual_metadata T requests color packetCodes hpacketCodes hcolorBound x p hc
      (fun U hU => ⟨(hm U hU).1, (hm U hU).2.2.1, (hm U hU).2.2.2⟩) hs
  obtain ⟨family, hfamily, hl, hs, hfinite⟩ :=
    exists_coherent_tagged_actual_source_family_selection F boxes selected codes catalogue hlookupBound
      hlocal hshift extra heLocal heShift margin hM negative hmesh hL hcore hexcl hcandidate
      id Allowed (by omega) (by omega) hpoint
  have ha (x : FreeBinaryShift 4) (p : Site 4) :
      PacketColorKeyAllowed B G colors packetCodes (extra x p) (family x p) := (hfamily x p).1
  have hm (x : FreeBinaryShift 4) (p : Site 4) :=
    PacketColorKeyAllowed.actual_metadata (family x p) requests color packetCodes hcolorBound x p (ha x p)
  refine ⟨family, (fun x p => (ha x p).count), (fun x p => (hfamily x p).2.1), hm,
    (fun x p => (ha x p).slots), ?_, (fun x p => (hfamily x p).2.2.1),
    (fun x p => (hfamily x p).2.2.2), hl, hs, ?_, hfinite⟩
  · intro x p hn
    obtain ⟨U, hU⟩ := hn
    obtain ⟨k, hk, _⟩ := (hm x p U hU).2.2.2
    exact actualSourcePotentialPacketRequests_canonical F boxes margin x p ⟨k, hk⟩
  · intro x p q U V hU hV hne hnear hslot
    by_cases hpq : p = q
    · subst q
      exact hne (Prod.ext rfl ((ha x p).slots U hU V hV hslot))
    · obtain ⟨k, hk, hUk⟩ := (hm x p U hU).2.2.2
      obtain ⟨l, hl, hVl⟩ := (hm x q V hV).2.2.2
      have hn := hcolorProper x p q k l hk hl (fun he => hpq (congrArg Prod.fst he)) hnear
      apply hn
      omega

end ContinuousRectangleTilings
