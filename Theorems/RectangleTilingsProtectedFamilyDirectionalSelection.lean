import Theorems.RectangleTilingsCompactRequestIdentity

/-!
# Directional admissibility is determined by the actual finite chart

Every nonempty carrier-owner intersection has a site in the bounded
relative support. At that site the finite normalized chart records the
entire actual owner box. Thus all literal widths, designated kinds and
boundary gaps can be checked before coherent family selection.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Topology Classical

theorem literalBoxIntersection_translate {d : ℕ} (B C : HalfOpenLatticeBox d) (g : Site d) :
    (literalBoxIntersection B C).translate g = literalBoxIntersection (B.translate g) (C.translate g) := by
  apply HalfOpenLatticeBox.ext <;> funext i
  all_goals simp only [literalBoxIntersection, HalfOpenLatticeBox.translate, Pi.add_apply]; omega

namespace RelativeProtectedPacketFamily

variable {P : Finset (Box 4)} {movie : Fin 4} {window extent pitch clearance : ℕ}

def ChartDirectional (T : RelativeProtectedPacketFamily P movie window extent pitch clearance)
    {L H : ℕ} (code : NormalizedCoarseChartCode 4 L H) (M g0 B0 G : ℕ) : Prop :=
  ∀ U ∈ T.packets, ∀ k : Fin U.geometry.count, ∀ delta : ↥(latticeCube 4 L),
    delta.val ∈ (U.geometry.box k).cells →
    DirectionalHoleAdmissible (decodeRelativeBox (code delta))
      (literalBoxIntersection (U.geometry.box k) (decodeRelativeBox (code delta)))
      movie M g0 B0 G (U.hole_kind k)

def PhysicalDirectional (T : RelativeProtectedPacketFamily P movie window extent pitch clearance)
    {nearFactor gap : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap)
    (x : FreeBinaryShift 4) (p : Site 4) (M g0 B0 G : ℕ) : Prop :=
  ∀ U ∈ T.packets, ∀ k : Fin U.geometry.count, ∀ owner : Site 4,
    (∃ z, z ∈ ((U.geometry.box k).translate p).cells ∧ z ∈ (F.boxAt x owner).cells) →
    DirectionalHoleAdmissible (F.boxAt x owner)
      (literalBoxIntersection ((U.geometry.box k).translate p) (F.boxAt x owner))
      movie M g0 B0 G (U.hole_kind k)

theorem chartDirectional_iff_physical
    (T : RelativeProtectedPacketFamily P movie window extent pitch clearance)
    {nearFactor gap L M g0 B0 G : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap)
    (hwindow : window ≤ L) (x : FreeBinaryShift 4) (p : Site 4) :
    T.ChartDirectional (normalizedCoarseChartCode F L x p) M g0 B0 G ↔
      T.PhysicalDirectional F x p M g0 B0 G := by
  constructor
  · intro h U hU k owner hne
    obtain ⟨z, hzU, hzOwner⟩ := hne
    have hpz : p + (z - p) = z := by abel
    have hz : z - p ∈ (U.geometry.box k).cells :=
      ((U.geometry.box k).mem_translate_iff p (z - p)).mp (hpz.symm ▸ hzU)
    have hdelta : z - p ∈ latticeCube 4 L := by
      apply (mem_latticeCube _).mpr
      intro i
      have hb := (mem_latticeCube _).mp (U.bound k (z - p) hz) i
      have hw : (window : ℤ) ≤ L := by exact_mod_cast hwindow
      exact hb.trans hw
    let delta : ↥(latticeCube 4 L) := ⟨z - p, hdelta⟩
    have had := h U hU k delta hz
    have howner : decodeRelativeBox (normalizedCoarseChartCode F L x p delta) =
        (F.boxAt x owner).translate (-p) := by
      rw [normalizedCoarseChartCode_decodes]
      change (F.boxAt x (p + (z - p))).translate (-p) = _
      rw [hpz, F.boxAt_agrees_on_box x hzOwner]
    rw [howner] at had
    have ht := had.translate p
    rw [literalBoxIntersection_translate, HalfOpenLatticeBox.translate_add,
      add_neg_cancel, HalfOpenLatticeBox.translate_zero] at ht
    exact ht
  · intro h U hU k delta hz
    have had := h U hU k (p + delta.val) ⟨p + delta.val,
      ((U.geometry.box k).mem_translate_iff p delta.val).mpr hz,
      F.boxAt_contains x (p + delta.val)⟩
    have ht := had.translate (-p)
    rw [literalBoxIntersection_translate, HalfOpenLatticeBox.translate_add,
      neg_add_cancel, HalfOpenLatticeBox.translate_zero] at ht
    rw [normalizedCoarseChartCode_decodes]
    exact ht

theorem physicalDirectional_congr
    (T : RelativeProtectedPacketFamily P movie window extent pitch clearance)
    {nearFactor gap L M g0 B0 G : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap)
    (hwindow : window ≤ L) {x y : FreeBinaryShift 4} {p q : Site 4}
    (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q) :
    T.PhysicalDirectional F x p M g0 B0 G ↔ T.PhysicalDirectional F y q M g0 B0 G := by
  rw [← T.chartDirectional_iff_physical F hwindow x p,
    ← T.chartDirectional_iff_physical F hwindow y q, he]

end RelativeProtectedPacketFamily

theorem exists_coherent_directional_protected_family_selection
    {nearFactor gap A window L extent pitch clearance M g0 B0 G : ℕ}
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
      (family certificate).PhysicalDirectional F x p M g0 B0 G ∧
      ∀ D, (family certificate).positiveRegion.normalizedVector F x p D = target (key x p) D) :
    ∃ selected : FreeBinaryShift 4 → Site 4 → Y,
      (∀ x p, Allowed (key x p) (selected x p) ∧
        (∀ center ∈ (family (selected x p)).centers, ∀ i,
          p i + center i ∈ actualEndpointLevels F x A p i) ∧
        (family (selected x p)).PhysicalDirectional F x p M g0 B0 G ∧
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
    (family certificate).PhysicalDirectional F x p M g0 B0 G ∧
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
  · apply and_congr
    · exact (family certificate).physicalDirectional_congr F hwindow hc
    · exact forall_congr' (fun D => by
        rw [(family certificate).positiveRegion.normalizedVector_congr F hc hwindow D])

theorem physicalDirectional_owner_packet_fragments
    {nearFactor gap A R window extent pitch clearance M g0 B0 G : ℕ}
    {P : Finset (Box 4)} {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (family : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacketFamily P movie window extent pitch clearance)
    (hwindow : window ≤ R * F.scale)
    (hreal : ∀ x p U, U ∈ (family x p).packets → ∀ i,
      p i + U.center i ∈ actualEndpointLevels F x A p i)
    (hphysical : ∀ x p, (family x p).PhysicalDirectional F x p M g0 B0 G)
    (x : FreeBinaryShift 4) (owner : Site 4)
    (r : PacketCarrierIndex (positiveFamilyOwnerPacket F family hwindow hreal x owner))
    (hr : r ∈ activePacketOwnerFragments (positiveFamilyOwnerPacket F family hwindow hreal x owner) owner) :
    DirectionalHoleAdmissible (F.boxAt x owner)
      (packetOwnerFragment (positiveFamilyOwnerPacket F family hwindow hreal x owner) owner r)
      movie M g0 B0 G (r.1.2.val.hole_kind r.2) := by
  obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hr).2
  have hz' := (mem_literalBoxIntersection _ _ z).mp
    (((packetOwnerFragment (positiveFamilyOwnerPacket F family hwindow hreal x owner) owner r).mem_finsetCells_iff z).mp hz)
  exact hphysical x r.1.1.val r.1.2.val r.1.2.property r.2 owner ⟨z, hz'⟩

end ContinuousRectangleTilings
