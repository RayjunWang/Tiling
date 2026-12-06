import Theorems.RectangleTilingsPositiveOverlay

/-!
# Coherent selection of complete protected packet families

All packet boxes, private slots, kinds, internal guards and hole labels are
selected together. Matching actual finite charts transports the physical
endpoint tests and the complete owner vector, so validity congruence is proved.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

structure RelativeProtectedPacketFamily (P : Finset (Box 4)) (movie : Fin 4)
    (window extent pitch clearance : ℕ) where
  packets : Finset (RelativeProtectedPacket P movie window extent pitch clearance)
  disjoint : (↑packets : Set (RelativeProtectedPacket P movie window extent pitch clearance)).PairwiseDisjoint
    (fun T => T.positiveRegion.region)

namespace RelativeProtectedPacketFamily

variable {P : Finset (Box 4)} {movie : Fin 4} {window extent pitch clearance : ℕ}

def positiveRegion (T : RelativeProtectedPacketFamily P movie window extent pitch clearance) :
    RelativePositiveRegion P window where
  region := T.packets.biUnion (fun U => U.positiveRegion.region)
  bound z hz := by
    obtain ⟨U, _, hz⟩ := Finset.mem_biUnion.mp hz
    exact U.positiveRegion.bound z hz
  tiling := FiniteRegionTiling.biUnion T.packets _ T.disjoint (fun U _ => U.positiveRegion.tiling)

def carrierCount (T : RelativeProtectedPacketFamily P movie window extent pitch clearance) : ℕ :=
  ∑ U ∈ T.packets, U.geometry.count

def centers (T : RelativeProtectedPacketFamily P movie window extent pitch clearance) : Finset (Site 4) :=
  T.packets.image (fun U => U.center)

theorem center_mem (T : RelativeProtectedPacketFamily P movie window extent pitch clearance)
    {U : RelativeProtectedPacket P movie window extent pitch clearance} (hU : U ∈ T.packets) :
    U.center ∈ T.centers := Finset.mem_image.mpr ⟨U, hU, rfl⟩

theorem atAnchor_region (T : RelativeProtectedPacketFamily P movie window extent pitch clearance)
    (p : Site 4) :
    T.positiveRegion.atAnchor p = T.packets.biUnion (fun U => U.positiveRegion.atAnchor p) := by
  change (T.packets.biUnion (fun U => U.positiveRegion.region)).image (fun z => p + z) = _
  rw [Finset.biUnion_image]
  rfl

end RelativeProtectedPacketFamily

/-- Every test depending on physical owner boxes is transported by the
actual normalized coarse chart. Pure request provenance and color constraints
remain in `Allowed`, and are selected jointly with the complete family. -/
theorem exists_coherent_protected_family_selection
    {nearFactor gap A window L extent pitch clearance : ℕ}
    {P : Finset (Box 4)} {movie : Fin 4} {Key Y : Type*} [Finite Key]
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (key : FreeBinaryShift 4 → Site 4 → Key)
    (hlocal : ∀ p, IsLocallyConstant (fun x => key x p))
    (hshift : ∀ g x p, key (shiftFree g x) (g + p) = key x p)
    (family : Y → RelativeProtectedPacketFamily P movie window extent pitch clearance)
    (Allowed : Key → Y → Prop)
    (target : Key → HalfOpenLatticeBox 4 → RectangleChargeRing P)
    (hwindow : window ≤ L) (hA : A * F.scale ≤ L)
    (hexists : ∀ x p, ∃ certificate : Y,
      Allowed (key x p) certificate ∧
      (∀ center ∈ (family certificate).centers, ∀ i,
        p i + center i ∈ actualEndpointLevels F x A p i) ∧
      ∀ D, (family certificate).positiveRegion.normalizedVector F x p D = target (key x p) D) :
    ∃ selected : FreeBinaryShift 4 → Site 4 → Y,
      (∀ x p, Allowed (key x p) (selected x p) ∧
        (∀ center ∈ (family (selected x p)).centers, ∀ i,
          p i + center i ∈ actualEndpointLevels F x A p i) ∧
        ∀ D, (family (selected x p)).positiveRegion.normalizedVector F x p D = target (key x p) D) ∧
      (∀ p, IsLocallyConstant (fun x => selected x p)) ∧
      (∀ g x p, selected (shiftFree g x) (g + p) = selected x p) ∧
      ∃ catalogue : Finset Y, ∀ x p, selected x p ∈ catalogue := by
  let jointKey := fun x p => (normalizedCoarseChartCode F L x p, key x p)
  have hJointLocal (p : Site 4) : IsLocallyConstant (fun x => jointKey x p) :=
    (normalizedCoarseChartCode_isLocallyConstant F L p).prodMk (hlocal p)
  have hJointShift (g : Site 4) (x : FreeBinaryShift 4) (p : Site 4) :
      jointKey (shiftFree g x) (g + p) = jointKey x p := by
    simp only [jointKey, normalizedCoarseChartCode_translate, hshift]
  let Valid := fun x p certificate => Allowed (key x p) certificate ∧
    (∀ center ∈ (family certificate).centers, ∀ i,
      p i + center i ∈ actualEndpointLevels F x A p i) ∧
    ∀ D, (family certificate).positiveRegion.normalizedVector F x p D = target (key x p) D
  apply exists_coherent_finite_key_selection jointKey hJointLocal hJointShift Valid hexists
  intro x p y q he certificate
  have hc := congrArg Prod.fst he
  have hk := congrArg Prod.snd he
  change normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q at hc
  change key x p = key y q at hk
  dsimp only [Valid]
  rw [hk]
  apply and_congr Iff.rfl
  apply and_congr
  · apply forall_congr'
    intro center
    apply imp_congr_right
    intro _
    exact forall_congr' (fun i => actual_normalized_endpoint_membership_congr F hc hA center i)
  · exact forall_congr' (fun D => by
      rw [(family certificate).positiveRegion.normalizedVector_congr F hc hwindow D])

end ContinuousRectangleTilings
