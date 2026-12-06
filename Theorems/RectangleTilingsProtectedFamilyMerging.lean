import Theorems.RectangleTilingsPrivateCompactPacketArrays

/-!
# Merge actual private compact component families

Distinct component request slots and actual endpoint separation prove all
cross-family disjointness at the common owner anchor. The resulting family
retains the exact sum of the component owner vectors and carrier counts.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem disjoint_site_translate_image {d : ℕ} {U V : Finset (Site d)} (hd : Disjoint U V) (p : Site d) :
    Disjoint (U.image (fun z => p + z)) (V.image (fun z => p + z)) := by
  apply Finset.disjoint_left.mpr
  intro z hzU hzV
  obtain ⟨u, hu, heu⟩ := Finset.mem_image.mp hzU
  obtain ⟨v, hv, hev⟩ := Finset.mem_image.mp hzV
  have huv : u = v := add_left_cancel (heu.trans hev.symm)
  exact Finset.disjoint_left.mp hd hu (huv.symm ▸ hv)

theorem RelativeProtectedPacket.disjoint_relative_region_of_actual_slots
    {nearFactor gap A R window extent slots pitch clearance : ℕ}
    {P : Finset (Box 4)} {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (p : Site 4)
    (U V : RelativeProtectedPacket P movie window extent pitch clearance)
    (hwindow : window ≤ R * F.scale)
    (hU : ∀ i, p i + U.center i ∈ actualEndpointLevels F x A p i)
    (hV : ∀ i, p i + V.center i ∈ actualEndpointLevels F x A p i)
    (hproper : V.kind.IsProper) (hsU : U.slot < slots) (hsV : V.slot < slots) (hslots : U.slot ≠ V.slot)
    (hfactor : 2 * A + 2 * R ≤ nearFactor) (hclear : extent ≤ clearance)
    (hbudget : extent + 2 * paletteTubeRadius slots pitch clearance ≤ gap) :
    Disjoint U.positiveRegion.region V.positiveRegion.region := by
  have hd := (U.atAnchor F x p hwindow hU).disjoint_region (V.atAnchor F x p hwindow hV)
    hproper hsU hsV (fun _ => hslots) hfactor hclear hbudget
  rw [U.atAnchor_region, V.atAnchor_region] at hd
  apply Finset.disjoint_left.mpr
  intro z hzU hzV
  exact Finset.disjoint_left.mp hd (Finset.mem_image.mpr ⟨z, hzU, rfl⟩)
    (Finset.mem_image.mpr ⟨z, hzV, rfl⟩)

namespace RelativeProtectedPacketFamily

section

variable {P : Finset (Box 4)} {movie : Fin 4} {window extent pitch clearance : ℕ}
    {ι : Type*} (S : Finset ι)
    (family : ι → RelativeProtectedPacketFamily P movie window extent pitch clearance)
    (hcross : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → ∀ U ∈ (family j).packets, ∀ V ∈ (family k).packets,
      Disjoint U.positiveRegion.region V.positiveRegion.region)

def merge : RelativeProtectedPacketFamily P movie window extent pitch clearance where
  packets := S.biUnion (fun j => (family j).packets)
  disjoint := by
    intro U hU V hV hne
    obtain ⟨j, hj, hU⟩ := Finset.mem_biUnion.mp hU
    obtain ⟨k, hk, hV⟩ := Finset.mem_biUnion.mp hV
    by_cases he : j = k
    · subst k
      exact (family j).disjoint hU hV hne
    · exact hcross j hj k hk he U hU V hV

theorem merge_region :
    (merge S family hcross).positiveRegion.region = S.biUnion (fun j => (family j).positiveRegion.region) := by
  ext z
  change z ∈ (S.biUnion (fun j => (family j).packets)).biUnion (fun U => U.positiveRegion.region) ↔
    z ∈ S.biUnion (fun j => (family j).packets.biUnion (fun U => U.positiveRegion.region))
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨U, ⟨j, hj, hU⟩, hz⟩
    exact ⟨j, hj, U, hU, hz⟩
  · rintro ⟨j, hj, U, hU, hz⟩
    exact ⟨U, ⟨j, hj, hU⟩, hz⟩

theorem merge_atAnchor (p : Site 4) :
    (merge S family hcross).positiveRegion.atAnchor p = S.biUnion (fun j => (family j).positiveRegion.atAnchor p) := by
  change ((merge S family hcross).positiveRegion.region).image (fun z => p + z) = _
  rw [merge_region, Finset.biUnion_image]
  rfl

theorem merge_carrierCount
    (hsets : (↑S : Set ι).PairwiseDisjoint (fun j => (family j).packets)) :
    (merge S family hcross).carrierCount = ∑ j ∈ S, (family j).carrierCount := by
  unfold carrierCount merge
  rw [Finset.sum_biUnion hsets]

theorem merge_vector {nearFactor gap : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap)
    (x : FreeBinaryShift 4) (p : Site 4) (H : HalfOpenLatticeBox 4) :
    actualCarrierVector F x P ((merge S family hcross).positiveRegion.atAnchor p) H =
      ∑ j ∈ S, actualCarrierVector F x P ((family j).positiveRegion.atAnchor p) H := by
  rw [merge_atAnchor]
  apply actualCarrierVector_biUnion F x P S
  intro j hj k hk hne
  apply disjoint_site_translate_image
  apply Finset.disjoint_left.mpr
  intro z hzJ hzK
  obtain ⟨U, hU, hzU⟩ := Finset.mem_biUnion.mp hzJ
  obtain ⟨V, hV, hzV⟩ := Finset.mem_biUnion.mp hzK
  exact Finset.disjoint_left.mp (hcross j hj k hk hne U hU V hV) hzU hzV

theorem merge_physicalDirectional {nearFactor gap M g0 B0 G : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (p : Site 4)
    (hd : ∀ j ∈ S, (family j).PhysicalDirectional F x p M g0 B0 G) :
    (merge S family hcross).PhysicalDirectional F x p M g0 B0 G := by
  intro U hU k owner hne
  obtain ⟨j, hj, hU⟩ := Finset.mem_biUnion.mp hU
  exact hd j hj U hU k owner hne

end

end RelativeProtectedPacketFamily

theorem exists_actual_merged_protected_family
    {nearFactor gap A R window extent slots pitch clearance M g0 B0 G count perComponent : ℕ}
    {P : Finset (Box 4)} {movie : Fin 4} {ι : Type*}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (p : Site 4)
    (S : Finset ι) (family : ι → RelativeProtectedPacketFamily P movie window extent pitch clearance)
    (hwindow : window ≤ R * F.scale)
    (hreal : ∀ j ∈ S, ∀ center ∈ (family j).centers, ∀ i,
      p i + center i ∈ actualEndpointLevels F x A p i)
    (hmeta : ∀ j ∈ S, ∀ U ∈ (family j).packets, U.kind.IsProper ∧ U.slot < slots ∧ U.internal_margin = G)
    (hslotCross : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → ∀ U ∈ (family j).packets, ∀ V ∈ (family k).packets,
      U.slot ≠ V.slot)
    (hslotLocal : ∀ j ∈ S, ∀ U ∈ (family j).packets, ∀ V ∈ (family j).packets, U.slot = V.slot → U = V)
    (hfactor : 2 * A + 2 * R ≤ nearFactor) (hclear : extent ≤ clearance)
    (hbudget : extent + 2 * paletteTubeRadius slots pitch clearance ≤ gap)
    (hcount : S.card ≤ count) (hsize : ∀ j ∈ S, (family j).carrierCount ≤ perComponent)
    (hdirectional : ∀ j ∈ S, (family j).PhysicalDirectional F x p M g0 B0 G) :
    ∃ T : RelativeProtectedPacketFamily P movie window extent pitch clearance,
      T.carrierCount ≤ count * perComponent ∧
      (∀ center ∈ T.centers, ∀ i, p i + center i ∈ actualEndpointLevels F x A p i) ∧
      (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < slots ∧ U.internal_margin = G) ∧
      (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
      (∀ U ∈ T.packets, ∃ j ∈ S, U ∈ (family j).packets) ∧
      T.PhysicalDirectional F x p M g0 B0 G ∧
      ∀ H, actualCarrierVector F x P (T.positiveRegion.atAnchor p) H =
        ∑ j ∈ S, actualCarrierVector F x P ((family j).positiveRegion.atAnchor p) H := by
  have hcross : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → ∀ U ∈ (family j).packets, ∀ V ∈ (family k).packets,
      Disjoint U.positiveRegion.region V.positiveRegion.region := by
    intro j hj k hk hne U hU V hV
    exact U.disjoint_relative_region_of_actual_slots F x p V hwindow
      (hreal j hj U.center ((family j).center_mem hU))
      (hreal k hk V.center ((family k).center_mem hV))
      (hmeta k hk V hV).1 (hmeta j hj U hU).2.1 (hmeta k hk V hV).2.1
      (hslotCross j hj k hk hne U hU V hV) hfactor hclear hbudget
  have hsets : (↑S : Set ι).PairwiseDisjoint (fun j => (family j).packets) := by
    intro j hj k hk hne
    exact Finset.disjoint_left.mpr (fun U hU hV => hslotCross j hj k hk hne U hU U hV rfl)
  let T := RelativeProtectedPacketFamily.merge S family hcross
  refine ⟨T, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [RelativeProtectedPacketFamily.merge_carrierCount S family hcross hsets]
    calc
      _ ≤ ∑ _j ∈ S, perComponent := Finset.sum_le_sum hsize
      _ = S.card * perComponent := by simp
      _ ≤ _ := Nat.mul_le_mul_right perComponent hcount
  · intro center hc i
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨j, hj, hU⟩ := Finset.mem_biUnion.mp hU
    exact hreal j hj U.center ((family j).center_mem hU) i
  · intro U hU
    obtain ⟨j, hj, hU⟩ := Finset.mem_biUnion.mp hU
    exact hmeta j hj U hU
  · intro U hU V hV he
    obtain ⟨j, hj, hU⟩ := Finset.mem_biUnion.mp hU
    obtain ⟨k, hk, hV⟩ := Finset.mem_biUnion.mp hV
    by_cases hjk : j = k
    · subst k
      exact hslotLocal j hj U hU V hV he
    · exact False.elim (hslotCross j hj k hk hjk U hU V hV he)
  · intro U hU
    exact Finset.mem_biUnion.mp hU
  · exact RelativeProtectedPacketFamily.merge_physicalDirectional S family hcross F x p hdirectional
  · exact RelativeProtectedPacketFamily.merge_vector S family hcross F x p

end ContinuousRectangleTilings
