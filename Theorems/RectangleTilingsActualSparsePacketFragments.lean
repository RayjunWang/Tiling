import Theorems.RectangleTilingsActualRunDirectionalHoles

/-!
# Global medium separation of actual packet-owner fragments

Different requests use the proved sparse private palette geometry; boxes
of one request use its retained internal lane guard. Clipping to any owner
preserves the same literal `SeparatedBy G` certificate.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem HalfOpenLatticeBox.SeparatedBy.weaken_gap {d : ℕ} {B C : HalfOpenLatticeBox d}
    {large small : ℤ} (h : B.SeparatedBy C large) (hg : small ≤ large) : B.SeparatedBy C small := by
  obtain ⟨i, h | h⟩ := h
  · exact ⟨i, Or.inl (by omega)⟩
  · exact ⟨i, Or.inr (by omega)⟩

theorem HalfOpenLatticeBox.SeparatedBy.literal_intersections {d : ℕ} {B C : HalfOpenLatticeBox d}
    {G : ℤ} (h : B.SeparatedBy C G) (D E : HalfOpenLatticeBox d) :
    (literalBoxIntersection B D).SeparatedBy (literalBoxIntersection C E) G := by
  obtain ⟨i, h | h⟩ := h
  · refine ⟨i, Or.inl ?_⟩
    change min _ _ + G ≤ max _ _
    have hmin : min (B.upper i) (D.upper i) ≤ B.upper i := min_le_left _ _
    have hmax : C.lower i ≤ max (C.lower i) (E.lower i) := le_max_left _ _
    omega
  · refine ⟨i, Or.inr ?_⟩
    change min _ _ + G ≤ max _ _
    have hmin : min (C.upper i) (E.upper i) ≤ C.upper i := min_le_left _ _
    have hmax : B.lower i ≤ max (B.lower i) (D.lower i) := le_max_left _ _
    omega

theorem actual_sparse_packet_fragments_separated
    {nearFactor gap A R extent colors pitch clearance guard : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (P : Finset (Box 4))
    {α : Type*} (anchor : α → Site 4) (color : α → ℕ) (kind : α → CoreRodPaletteKind)
    (packet : ∀ a, ActualProtectedPositivePacket F x P A R extent pitch clearance (anchor a) (3 * color a + 1) (kind a))
    (hproper : ∀ a, (kind a).IsProper) (hcolors : ∀ a, color a < colors)
    (hcolor : ∀ a b, a ≠ b → CoordinateDistLE ((2 * (R + 1)) * F.scale) (anchor b) (anchor a) → color a ≠ color b)
    (hinternal : ∀ a, Pairwise fun k l => ((packet a).packet.box k).SeparatedBy ((packet a).packet.box l) (guard : ℤ))
    (hfactor : 2 * A + 2 * (R + 1) ≤ nearFactor) (hclear : extent + guard ≤ clearance)
    (hguard : guard ≤ pitch)
    (hbudget : extent + guard + 2 * paletteTubeRadius colors (3 * pitch) clearance ≤ gap)
    (owner : HalfOpenLatticeBox 4)
    (holes : Finset (Σ a : α, Fin (packet a).packet.count))
    (hactive : ∀ r ∈ holes, ∃ z, z ∈ ((packet r.1).packet.box r.2).cells ∧ z ∈ owner.cells) :
    (holes : Set (Σ a : α, Fin (packet a).packet.count)).Pairwise fun r s =>
      (literalBoxIntersection ((packet r.1).packet.box r.2) owner).SeparatedBy
        (literalBoxIntersection ((packet s.1).packet.box s.2) owner) (guard : ℤ) := by
  intro r hr s hs hne
  rcases r with ⟨a, k⟩
  rcases s with ⟨b, l⟩
  apply HalfOpenLatticeBox.SeparatedBy.literal_intersections
  by_cases hab : a = b
  · subst b
    apply hinternal a
    intro hkl
    exact hne (by cases hkl; rfl)
  · obtain ⟨z, hz, _⟩ := hactive ⟨a, k⟩ hr
    obtain ⟨w, hw, _⟩ := hactive ⟨b, l⟩ hs
    exact actual_sparse_palette_separatedBy F x ((packet a).packet.palette k) ((packet b).packet.palette l)
      (fun i => lt_of_le_of_lt (hz i).1 (hz i).2) (fun i => lt_of_le_of_lt (hw i).1 (hw i).2)
      (hproper b) (hcolors a) (hcolors b) (packet a).levels (packet b).levels ((packet a).near k)
      ((packet b).near l) (hcolor a b hab) hfactor hclear hguard hbudget

theorem BoundedActualRunPacketChoice.internal_separated_at_least
    {nearFactor gap minimum extent pitch clearance slot K G : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {anchor : Site 4} {run : Fin 4} {start finish : ℤ} {D E : HalfOpenLatticeBox 4}
    {active : Prop} {vector : HalfOpenLatticeBox 4 → RectangleChargeRing P}
    (C : BoundedActualRunPacketChoice F x P minimum extent pitch clearance anchor slot run start finish D E active vector K)
    (hG : G ≤ C.internal_margin) :
    Pairwise fun k l => (C.packet.packet.box k).SeparatedBy (C.packet.packet.box l) (G : ℤ) := by
  intro k l hne
  apply (C.internal_separated hne).weaken_gap
  exact_mod_cast hG

end ContinuousRectangleTilings
