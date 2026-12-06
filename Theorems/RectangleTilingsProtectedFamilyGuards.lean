import Theorems.RectangleTilingsProtectedFamilyResiduals

/-!
# Medium separation for all actual selected owner holes

Different selected packets use the actual sparse private palettes. A
packet's retained internal guard handles its distinct carrier boxes.
The same proof covers packets at one source and at different sources.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem protected_family_owner_fragments_separated
    {nearFactor gap A R window extent colors pitch clearance guard : ℕ}
    {P : Finset (Box 4)} {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (family : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacketFamily P movie window extent pitch clearance)
    (hwindow : window ≤ R * F.scale)
    (hreal : ∀ x p U, U ∈ (family x p).packets → ∀ i,
      p i + U.center i ∈ actualEndpointLevels F x A p i)
    (hproper : ∀ x p U, U ∈ (family x p).packets → U.kind.IsProper)
    (hslots : ∀ x p U, U ∈ (family x p).packets → ∃ c < colors, U.slot = 3 * c + 1)
    (hindices : ∀ x p q U V, U ∈ (family x p).packets → V ∈ (family x q).packets →
      (p, U) ≠ (q, V) → CoordinateDistLE ((2 * (R + 1)) * F.scale) q p → U.slot ≠ V.slot)
    (hinternal : ∀ x p U, U ∈ (family x p).packets → guard ≤ U.internal_margin)
    (hfactor : 2 * A + 2 * (R + 1) ≤ nearFactor)
    (hclear : extent + guard ≤ clearance) (hguard : guard ≤ pitch)
    (hbudget : extent + guard + 2 * paletteTubeRadius colors (3 * pitch) clearance ≤ gap)
    (x : FreeBinaryShift 4) (owner : Site 4) :
    (activePacketOwnerFragments (positiveFamilyOwnerPacket F family hwindow hreal x owner) owner :
        Set (PacketCarrierIndex (positiveFamilyOwnerPacket F family hwindow hreal x owner))).Pairwise
      (fun r s =>
        (packetOwnerFragment (positiveFamilyOwnerPacket F family hwindow hreal x owner) owner r).SeparatedBy
        (packetOwnerFragment (positiveFamilyOwnerPacket F family hwindow hreal x owner) owner s) (guard : ℤ)) := by
  let packet := positiveFamilyOwnerPacket F family hwindow hreal x owner
  have hactive (r : PacketCarrierIndex packet) (hr : r ∈ activePacketOwnerFragments packet owner) :
      ∃ z, z ∈ ((packet r.1).packet.box r.2).cells ∧ z ∈ (F.boxAt x owner).cells := by
    obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hr).2
    exact ⟨z, (mem_literalBoxIntersection _ _ z).mp
      (((packetOwnerFragment packet owner r).mem_finsetCells_iff z).mp hz)⟩
  intro r hr s hs hne
  rcases r with ⟨a, k⟩
  rcases s with ⟨b, l⟩
  apply HalfOpenLatticeBox.SeparatedBy.literal_intersections
  by_cases hab : a = b
  · subst b
    have hkl : k ≠ l := by
      intro he
      exact hne (by cases he; rfl)
    have hG : (guard : ℤ) ≤ a.2.val.internal_margin := by
      exact_mod_cast hinternal x a.1.val a.2.val a.2.property
    have hbase := (a.2.val.internal_separated hkl).weaken_gap hG
    exact hbase.translate a.1.val
  · obtain ⟨z, hzk, _⟩ := hactive ⟨a, k⟩ hr
    obtain ⟨w, hwl, _⟩ := hactive ⟨b, l⟩ hs
    obtain ⟨c, hc, hec⟩ := hslots x a.1.val a.2.val a.2.property
    obtain ⟨e, he, hee⟩ := hslots x b.1.val b.2.val b.2.property
    have hSk : CoreRodPalette ((packet a).packet.box k) (packet a).center (extent : ℤ) (pitch : ℤ)
        (clearance : ℤ) (3 * c + 1) a.2.val.kind := by
      rw [← hec]
      exact (packet a).packet.palette k
    have hTl : CoreRodPalette ((packet b).packet.box l) (packet b).center (extent : ℤ) (pitch : ℤ)
        (clearance : ℤ) (3 * e + 1) b.2.val.kind := by
      rw [← hee]
      exact (packet b).packet.palette l
    have hraw : (a.1.val, a.2.val) ≠ (b.1.val, b.2.val) := by
      intro heq
      have hp : a.1 = b.1 := Subtype.ext (congrArg Prod.fst heq)
      rcases a with ⟨pa, Ua⟩
      rcases b with ⟨pb, Ub⟩
      dsimp only at hp heq
      subst pb
      have hU : Ua = Ub := Subtype.ext (congrArg Prod.snd heq)
      subst Ub
      exact hab rfl
    exact actual_sparse_palette_separatedBy F x hSk hTl
      (fun i => lt_of_le_of_lt (hzk i).1 (hzk i).2)
      (fun i => lt_of_le_of_lt (hwl i).1 (hwl i).2)
      (hproper x b.1.val b.2.val b.2.property) hc he (packet a).levels (packet b).levels
      ((packet a).near k) ((packet b).near l)
      (fun hclose hce => hindices x a.1.val b.1.val a.2.val b.2.val a.2.property b.2.property hraw hclose
        (by rw [hec, hee, hce])) hfactor hclear hguard hbudget

end ContinuousRectangleTilings
