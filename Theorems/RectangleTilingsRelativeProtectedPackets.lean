import Theorems.RectangleTilingsJointPaletteLocalCodes

/-!
# Relative protected positive packets

The complete geometric packet, private index, internal medium separation
and per-carrier directional labels live in relative coordinates. Actual
realization requires only the already-proved endpoint membership condition.
Every box, original tiling and charge region translates literally.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem protectedLaneLower_add (center shift pitch clearance : ℤ) (slot : ℕ) (side : Bool) :
    protectedLaneLower (shift + center) pitch clearance slot side = shift + protectedLaneLower center pitch clearance slot side := by
  cases side <;> simp only [protectedLaneLower, Bool.false_eq_true, if_false, if_true] <;> ring

theorem InProtectedLane.translate {d : ℕ} {B : HalfOpenLatticeBox d} {center : Site d}
    {pitch clearance : ℤ} {slot : ℕ} {side : Bool} {i : Fin d}
    (h : InProtectedLane B center pitch clearance slot side i) (g : Site d) :
    InProtectedLane (B.translate g) (g + center) pitch clearance slot side i := by
  simp only [InProtectedLane, HalfOpenLatticeBox.translate, Pi.add_apply, protectedLaneLower_add]
  exact ⟨by have hh := h.1; omega, by have hh := h.2; omega⟩

def CoreRodPalette.translate {B : HalfOpenLatticeBox 4} {center : Site 4}
    {extent pitch clearance : ℤ} {slot : ℕ} {kind : CoreRodPaletteKind}
    (h : CoreRodPalette B center extent pitch clearance slot kind) (g : Site 4) :
    CoreRodPalette (B.translate g) (g + center) extent pitch clearance slot kind := by
  cases kind with
  | core cuts =>
    refine ⟨h.side, ?_, fun i hi => (h.free_lane i hi).translate g⟩
    intro i hi
    have ht := h.cut_tube i hi
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply]
    constructor <;> omega
  | rod face run =>
    refine ⟨h.side, ?_, fun i hf hr => (h.free_lane i hf hr).translate g⟩
    have ht := h.face_tube
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply]
    constructor <;> omega

def ProtectedPositivePacket.translate {P : Finset (Box 4)} {center : Site 4}
    {extent pitch clearance : ℤ} {slot : ℕ} {kind : CoreRodPaletteKind}
    (T : ProtectedPositivePacket P center extent pitch clearance slot kind) (g : Site 4) :
    ProtectedPositivePacket P (g + center) extent pitch clearance slot kind where
  count := T.count
  box k := (T.box k).translate g
  internal_disjoint := fun _ _ hne => HalfOpenLatticeBox.disjoint_translate (T.internal_disjoint hne) g
  palette k := (T.palette k).translate g
  tiling := by
    have ht := T.tiling.translate_image g
    simpa only [Finset.biUnion_image, HalfOpenLatticeBox.finsetCells_translate_image] using ht

theorem ProtectedPositivePacket.translate_region {P : Finset (Box 4)} {center : Site 4}
    {extent pitch clearance : ℤ} {slot : ℕ} {kind : CoreRodPaletteKind}
    (T : ProtectedPositivePacket P center extent pitch clearance slot kind) (g : Site 4) :
    (T.translate g).region = T.region.image (fun z => g + z) := by
  change (Finset.univ.biUnion (fun k : Fin T.count => ((T.box k).translate g).finsetCells)) =
    (Finset.univ.biUnion (fun k : Fin T.count => (T.box k).finsetCells)).image (fun z => g + z)
  rw [Finset.biUnion_image]
  apply Finset.biUnion_congr rfl
  intro k _
  exact (T.box k).finsetCells_translate_image g

structure RelativeProtectedPacket (P : Finset (Box 4)) (movie : Fin 4) (window extent pitch clearance : ℕ) where
  center : Site 4
  slot : ℕ
  kind : CoreRodPaletteKind
  geometry : ProtectedPositivePacket P center (extent : ℤ) (pitch : ℤ) (clearance : ℤ) slot kind
  bound : ∀ k z, z ∈ (geometry.box k).cells → z ∈ latticeCube 4 window
  internal_margin : ℕ
  internal_separated : Pairwise fun k l => (geometry.box k).SeparatedBy (geometry.box l) (internal_margin : ℤ)
  hole_kind : Fin geometry.count → DirectionalHoleKind movie

namespace RelativeProtectedPacket

variable {P : Finset (Box 4)} {movie : Fin 4} {window extent pitch clearance : ℕ}

def positiveRegion (T : RelativeProtectedPacket P movie window extent pitch clearance) : RelativePositiveRegion P window where
  region := T.geometry.region
  bound z hz := by
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hz
    exact T.bound k z (((T.geometry.box k).mem_finsetCells_iff z).mp hk)
  tiling := T.geometry.tiling

def atAnchor {nearFactor gap A R : ℕ} (T : RelativeProtectedPacket P movie window extent pitch clearance)
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (anchor : Site 4)
    (hwindow : window ≤ R * F.scale)
    (hreal : ∀ i, anchor i + T.center i ∈ actualEndpointLevels F x A anchor i) :
    ActualProtectedPositivePacket F x P A R extent pitch clearance anchor T.slot T.kind where
  center := anchor + T.center
  packet := T.geometry.translate anchor
  levels := hreal
  near k z hz := by
    have hw : z - anchor ∈ (T.geometry.box k).cells := by
      intro i
      have hi := hz i
      change ((T.geometry.box k).translate anchor).lower i ≤ z i ∧ z i < ((T.geometry.box k).translate anchor).upper i at hi
      simp only [HalfOpenLatticeBox.translate, Pi.add_apply] at hi
      change (T.geometry.box k).lower i ≤ z i - anchor i ∧ z i - anchor i < (T.geometry.box k).upper i
      constructor <;> omega
    have hb := (mem_latticeCube (z - anchor)).mp (T.bound k (z - anchor) hw)
    intro i
    have ht : (window : ℤ) ≤ R * F.scale := by exact_mod_cast hwindow
    simpa only [Pi.sub_apply] using (hb i).trans ht

theorem atAnchor_region {nearFactor gap A R : ℕ} (T : RelativeProtectedPacket P movie window extent pitch clearance)
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (anchor : Site 4)
    (hwindow : window ≤ R * F.scale)
    (hreal : ∀ i, anchor i + T.center i ∈ actualEndpointLevels F x A anchor i) :
    (T.atAnchor F x anchor hwindow hreal).region = T.positiveRegion.atAnchor anchor :=
  T.geometry.translate_region anchor

end RelativeProtectedPacket

def ActualProtectedPositivePacket.normalizeProtected
    {nearFactor gap A R extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {anchor : Site 4} {kind : CoreRodPaletteKind}
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance anchor slot kind)
    (movie : Fin 4) (holeKind : Fin T.packet.count → DirectionalHoleKind movie) (margin : ℕ)
    (hsep : Pairwise fun k l => (T.packet.box k).SeparatedBy (T.packet.box l) (margin : ℤ)) :
    RelativeProtectedPacket P movie (R * F.scale) extent pitch clearance where
  center := -anchor + T.center
  slot := slot
  kind := kind
  geometry := T.packet.translate (-anchor)
  bound k z hz := by
    have hw : anchor + z ∈ (T.packet.box k).cells := by
      intro i
      have hi := hz i
      change ((T.packet.box k).translate (-anchor)).lower i ≤ z i ∧ z i < ((T.packet.box k).translate (-anchor)).upper i at hi
      simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply] at hi
      change (T.packet.box k).lower i ≤ anchor i + z i ∧ anchor i + z i < (T.packet.box k).upper i
      constructor <;> omega
    have hn := T.near k (anchor + z) hw
    apply (mem_latticeCube z).mpr
    intro i
    simpa only [Pi.add_apply, add_sub_cancel_left] using hn i
  internal_margin := margin
  internal_separated := fun _ _ hne => (hsep hne).translate (-anchor)
  hole_kind := holeKind

theorem ActualProtectedPositivePacket.normalizeProtected_region
    {nearFactor gap A R extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {anchor : Site 4} {kind : CoreRodPaletteKind}
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance anchor slot kind)
    (movie : Fin 4) (holeKind : Fin T.packet.count → DirectionalHoleKind movie) (margin : ℕ)
    (hsep : Pairwise fun k l => (T.packet.box k).SeparatedBy (T.packet.box l) (margin : ℤ)) :
    (T.normalizeProtected movie holeKind margin hsep).positiveRegion.atAnchor anchor = T.region := by
  change (T.packet.translate (-anchor)).region.image (fun z => anchor + z) = T.region
  rw [ProtectedPositivePacket.translate_region, siteImage_translate_add, add_neg_cancel]
  simp [ActualProtectedPositivePacket.region]

end ContinuousRectangleTilings
