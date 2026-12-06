import Theorems.RectangleTilingsDirectionalFillerInterface

/-!
# Positive pair clearance from sparse private palette indices

Use physical slot `3*color+1`. A halo of width G fits in the corresponding
three-slot block when G does not exceed one pitch. Actual global palette
separation of the halos gives the literal SeparatedBy G condition required
by the directional filler, including exchanged face/run directions.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

def paletteHalo {d : ℕ} (B : HalfOpenLatticeBox d) (guard : ℕ) : HalfOpenLatticeBox d :=
  ⟨fun i => B.lower i - (guard : ℤ), fun i => B.upper i + (guard : ℤ)⟩

theorem InProtectedLane.sparse_halo {d : ℕ} {B : HalfOpenLatticeBox d} {center : Site d}
    {pitch clearance color guard : ℕ} {side : Bool} {i : Fin d}
    (h : InProtectedLane B center (pitch : ℤ) (clearance : ℤ) (3 * color + 1) side i)
    (hguard : guard ≤ pitch) :
    InProtectedLane (paletteHalo B guard) center ((3 * pitch : ℕ) : ℤ) (clearance : ℤ) color side i := by
  have hg : (guard : ℤ) ≤ pitch := by exact_mod_cast hguard
  rcases h with ⟨hl, hu⟩
  cases side <;>
    simp only [InProtectedLane, protectedLaneLower, Bool.false_eq_true, if_false, if_true,
      paletteHalo, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at hl hu ⊢
  all_goals constructor <;> nlinarith

def CoreRodPalette.sparse_halo {B : HalfOpenLatticeBox 4} {center : Site 4}
    {extent pitch clearance color guard : ℕ} {kind : CoreRodPaletteKind}
    (T : CoreRodPalette B center (extent : ℤ) (pitch : ℤ) (clearance : ℤ) (3 * color + 1) kind)
    (hguard : guard ≤ pitch) :
    CoreRodPalette (paletteHalo B guard) center ((extent + guard : ℕ) : ℤ)
      ((3 * pitch : ℕ) : ℤ) (clearance : ℤ) color kind := by
  cases kind with
  | core cuts =>
    refine ⟨T.side, ?_, fun i hi => (T.free_lane i hi).sparse_halo hguard⟩
    intro i hi
    have h := T.cut_tube i hi
    simp only [paletteHalo, Nat.cast_add]
    exact ⟨by omega, by omega⟩
  | rod face run =>
    refine ⟨T.side, ?_, fun i hf hr => (T.free_lane i hf hr).sparse_halo hguard⟩
    have h := T.face_tube
    simp only [paletteHalo, Nat.cast_add]
    exact ⟨by omega, by omega⟩

theorem HalfOpenLatticeBox.separatedBy_zero_of_disjoint {d : ℕ} {B C : HalfOpenLatticeBox d}
    (hB : ∀ i, B.lower i < B.upper i) (hC : ∀ i, C.lower i < C.upper i)
    (hd : Disjoint B.cells C.cells) : B.SeparatedBy C 0 := by
  by_contra hn
  have hBC (i : Fin d) : C.lower i < B.upper i := by
    by_contra h
    exact hn ⟨i, Or.inl (by omega)⟩
  have hCB (i : Fin d) : B.lower i < C.upper i := by
    by_contra h
    exact hn ⟨i, Or.inr (by omega)⟩
  let z : Site d := fun i => max (B.lower i) (C.lower i)
  have hzB : z ∈ B.cells := fun i => ⟨le_max_left _ _, max_lt (hB i) (hBC i)⟩
  have hzC : z ∈ C.cells := fun i => ⟨le_max_right _ _, max_lt (hCB i) (hC i)⟩
  exact Set.disjoint_left.mp hd hzB hzC

theorem separatedBy_of_disjoint_paletteHalos {d guard : ℕ} {B C : HalfOpenLatticeBox d}
    (hB : ∀ i, B.lower i < B.upper i) (hC : ∀ i, C.lower i < C.upper i)
    (hd : Disjoint (paletteHalo B guard).cells (paletteHalo C guard).cells) :
    B.SeparatedBy C (guard : ℤ) := by
  have hg : (0 : ℤ) ≤ guard := Nat.cast_nonneg _
  obtain ⟨i, h | h⟩ := HalfOpenLatticeBox.separatedBy_zero_of_disjoint
    (B := paletteHalo B guard) (C := paletteHalo C guard)
    (fun i => by have h := hB i; change B.lower i - (guard : ℤ) < B.upper i + (guard : ℤ); omega)
    (fun i => by have h := hC i; change C.lower i - (guard : ℤ) < C.upper i + (guard : ℤ); omega) hd
  · exact ⟨i, Or.inl (by change B.upper i + (guard : ℤ) + 0 ≤ C.lower i - (guard : ℤ) at h; omega)⟩
  · exact ⟨i, Or.inr (by change C.upper i + (guard : ℤ) + 0 ≤ B.lower i - (guard : ℤ) at h; omega)⟩

theorem paletteHalo_point_near_original {d guard : ℕ} {B : HalfOpenLatticeBox d}
    (hB : ∀ i, B.lower i < B.upper i) {z : Site d} (hz : z ∈ (paletteHalo B guard).cells) :
    ∃ w ∈ B.cells, CoordinateDistLE guard z w := by
  let w : Site d := fun i => max (B.lower i) (min (z i) (B.upper i - 1))
  have hg : (0 : ℤ) ≤ guard := Nat.cast_nonneg _
  refine ⟨w, ?_, ?_⟩
  · intro i
    have hp := hB i
    have hm : w i ≤ B.upper i - 1 := max_le (by omega) (min_le_right _ _)
    exact ⟨le_max_left _ _, by omega⟩
  · intro i
    have hp := hz i
    change B.lower i - (guard : ℤ) ≤ z i ∧ z i < B.upper i + (guard : ℤ) at hp
    have hlow : z i - (guard : ℤ) ≤ w i :=
      (le_min (by omega) (by omega)).trans (le_max_right _ _)
    have hhigh : w i ≤ z i + (guard : ℤ) := max_le (by omega) ((min_le_left _ _).trans (by omega))
    rw [abs_le]
    exact ⟨by omega, by omega⟩

theorem sparse_palette_guard_le_scale {nearFactor gap colors extent pitch clearance guard : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (hcolors : 0 < colors) (hg : guard ≤ pitch)
    (hbudget : extent + guard + 2 * paletteTubeRadius colors (3 * pitch) clearance ≤ gap) :
    guard ≤ F.scale := by
  have hm := Nat.mul_le_mul_right (3 * pitch) (show 1 ≤ colors by omega)
  have hs := F.gap_lt_width
  dsimp only [paletteTubeRadius] at hbudget
  nlinarith

theorem actual_sparse_palette_separatedBy
    {nearFactor gap A R extent colors pitch clearance guard s t : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {B C : HalfOpenLatticeBox 4} {a b p q : Site 4} {kind₁ kind₂ : CoreRodPaletteKind}
    (hB : CoreRodPalette B a (extent : ℤ) (pitch : ℤ) (clearance : ℤ) (3 * s + 1) kind₁)
    (hC : CoreRodPalette C b (extent : ℤ) (pitch : ℤ) (clearance : ℤ) (3 * t + 1) kind₂)
    (hBpos : ∀ i, B.lower i < B.upper i) (hCpos : ∀ i, C.lower i < C.upper i)
    (hvalid : kind₂.IsProper) (hs : s < colors) (ht : t < colors)
    (hlevelsB : ∀ i, a i ∈ actualEndpointLevels F x A p i)
    (hlevelsC : ∀ i, b i ∈ actualEndpointLevels F x A q i)
    (hnearB : ∀ z ∈ B.cells, CoordinateDistLE (R * F.scale) z p)
    (hnearC : ∀ z ∈ C.cells, CoordinateDistLE (R * F.scale) z q)
    (hindices : CoordinateDistLE ((2 * (R + 1)) * F.scale) q p → s ≠ t)
    (hfactor : 2 * A + 2 * (R + 1) ≤ nearFactor) (hclear : extent + guard ≤ clearance)
    (hguard : guard ≤ pitch)
    (hbudget : extent + guard + 2 * paletteTubeRadius colors (3 * pitch) clearance ≤ gap) :
    B.SeparatedBy C (guard : ℤ) := by
  have hgscale := sparse_palette_guard_le_scale F (by omega : 0 < colors) hguard hbudget
  have hHaloNear {D : HalfOpenLatticeBox 4} {anchor : Site 4}
      (hpos : ∀ i, D.lower i < D.upper i)
      (hnear : ∀ z ∈ D.cells, CoordinateDistLE (R * F.scale) z anchor) :
      ∀ z ∈ (paletteHalo D guard).cells, CoordinateDistLE ((R + 1) * F.scale) z anchor := by
    intro z hz
    obtain ⟨w, hw, hzw⟩ := paletteHalo_point_near_original hpos hz
    exact (hzw.triangle (hnear w hw)).mono (by nlinarith)
  apply separatedBy_of_disjoint_paletteHalos hBpos hCpos
  exact actual_coreRodPalette_disjoint F x (hB.sparse_halo hguard) (hC.sparse_halo hguard)
    hvalid hs ht hlevelsB hlevelsC (hHaloNear hBpos hnearB) (hHaloNear hCpos hnearC)
    hindices hfactor hclear hbudget

end ContinuousRectangleTilings
