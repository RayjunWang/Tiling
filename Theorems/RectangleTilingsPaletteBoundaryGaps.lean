import Theorems.RectangleTilingsTerminalRunFragments

/-!
# Actual palette clearance at coarse owner boundaries

Cut coordinates cross their displayed plane. Other bounded coordinates
lie in private lanes away from that plane. Distinct actual endpoint planes
are separated by the regulated gap, so clipping a carrier to an actual
owner leaves either contact or the prescribed medium boundary clearance.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem endpoint_gap_of_separated_plane (point center boundary radius guard gap : ℤ)
    (hp : |point - center| ≤ radius) (hs : gap < |boundary - center|)
    (hb : radius + guard ≤ gap) : guard ≤ |point - boundary| := by
  have ht := abs_sub_le boundary point center
  rw [abs_sub_comm boundary point] at ht
  omega

theorem clipped_boundary_gaps_of_endpoint_avoidance (lo hi a b guard : ℤ)
    (hl : lo = a ∨ guard ≤ |lo - a|) (hu : hi = b ∨ guard ≤ |hi - b|) :
    (max lo a = a ∨ guard ≤ max lo a - a) ∧
      (min hi b = b ∨ guard ≤ b - min hi b) := by
  constructor
  · by_cases h : lo ≤ a
    · exact Or.inl (max_eq_right h)
    · right
      rw [max_eq_left (by omega)]
      rcases hl with he | hl
      · omega
      · rw [abs_of_pos (show 0 < lo - a by omega)] at hl
        exact hl
  · by_cases h : b ≤ hi
    · exact Or.inl (min_eq_right h)
    · right
      rw [min_eq_left (by omega)]
      rcases hu with he | hu
      · omega
      · rw [abs_of_neg (by omega)] at hu
        omega

theorem centered_interval_clipped_boundary_gaps (lo hi center a b extent guard gap : ℤ)
    (htube : center - extent ≤ lo ∧ hi ≤ center + extent)
    (hcross : lo ≤ center ∧ center ≤ hi)
    (ha : a ≠ center → gap < |a - center|) (hb : b ≠ center → gap < |b - center|)
    (hbudget : extent + guard ≤ gap) :
    (max lo a = a ∨ guard ≤ max lo a - a) ∧
      (min hi b = b ∨ guard ≤ b - min hi b) := by
  have hlo : |lo - center| ≤ extent := abs_le.mpr ⟨by omega, by omega⟩
  have hhi : |hi - center| ≤ extent := abs_le.mpr ⟨by omega, by omega⟩
  constructor
  · by_cases he : a = center
    · exact Or.inl (by rw [he]; exact max_eq_right hcross.1)
    · exact (clipped_boundary_gaps_of_endpoint_avoidance lo hi a hi guard
        (Or.inr (endpoint_gap_of_separated_plane lo center a extent guard gap hlo (ha he) hbudget))
        (Or.inl rfl)).1
  · by_cases he : b = center
    · exact Or.inl (by rw [he]; exact min_eq_right hcross.2)
    · exact (clipped_boundary_gaps_of_endpoint_avoidance lo hi lo b guard
        (Or.inl rfl)
        (Or.inr (endpoint_gap_of_separated_plane hi center b extent guard gap hhi (hb he) hbudget))).2

theorem InProtectedLane.endpoint_distance {d : ℕ} {B : HalfOpenLatticeBox d} {center : Site d}
    {pitch clearance : ℕ} {slot : ℕ} {side : Bool} {i : Fin d}
    (h : InProtectedLane B center (pitch : ℤ) (clearance : ℤ) slot side i)
    (hordered : B.lower i ≤ B.upper i) :
    (clearance : ℤ) ≤ |B.lower i - center i| ∧ (clearance : ℤ) ≤ |B.upper i - center i| := by
  have hp : (0 : ℤ) ≤ pitch := Nat.cast_nonneg _
  have hc : (0 : ℤ) ≤ clearance := Nat.cast_nonneg _
  have hm : (0 : ℤ) ≤ (slot : ℤ) * pitch := mul_nonneg (Nat.cast_nonneg _) hp
  cases side <;> simp only [InProtectedLane, protectedLaneLower, Bool.false_eq_true, if_false, if_true] at h
  · constructor <;> rw [abs_of_nonpos (by nlinarith)] <;> nlinarith
  · constructor <;> rw [abs_of_nonneg (by nlinarith)] <;> nlinarith

theorem InProtectedLane.clipped_boundary_gaps {d : ℕ} {B : HalfOpenLatticeBox d} {center : Site d}
    {slots pitch clearance slot guard gap : ℕ} {side : Bool} {i : Fin d}
    (h : InProtectedLane B center (pitch : ℤ) (clearance : ℤ) slot side i) (hs : slot < slots)
    (hordered : B.lower i ≤ B.upper i) (hguard : guard ≤ clearance)
    (a b : ℤ) (ha : a ≠ center i → (gap : ℤ) < |a - center i|)
    (hb : b ≠ center i → (gap : ℤ) < |b - center i|)
    (hbudget : paletteTubeRadius slots pitch clearance + guard ≤ gap) :
    (max (B.lower i) a = a ∨ (guard : ℤ) ≤ max (B.lower i) a - a) ∧
      (min (B.upper i) b = b ∨ (guard : ℤ) ≤ b - min (B.upper i) b) := by
  have ht := h.bounded_tube hs
  have hl : |B.lower i - center i| ≤ (paletteTubeRadius slots pitch clearance : ℤ) :=
    abs_le.mpr ⟨by omega, by omega⟩
  have hu : |B.upper i - center i| ≤ (paletteTubeRadius slots pitch clearance : ℤ) :=
    abs_le.mpr ⟨by omega, by omega⟩
  have hd := h.endpoint_distance hordered
  have hg : (guard : ℤ) ≤ clearance := by exact_mod_cast hguard
  have hbudget' : (paletteTubeRadius slots pitch clearance : ℤ) + (guard : ℤ) ≤ gap := by exact_mod_cast hbudget
  apply clipped_boundary_gaps_of_endpoint_avoidance
  · by_cases he : a = center i
    · exact Or.inr (by simpa only [he] using hg.trans hd.1)
    · exact Or.inr (endpoint_gap_of_separated_plane _ _ _ _ _ _ hl (ha he) hbudget')
  · by_cases he : b = center i
    · exact Or.inr (by simpa only [he] using hg.trans hd.2)
    · exact Or.inr (endpoint_gap_of_separated_plane _ _ _ _ _ _ hu (hb he) hbudget')

def CoreRodPaletteKind.IsCutAxis : CoreRodPaletteKind → Fin 4 → Prop
  | .core cuts, i => i ∈ cuts
  | .rod face _, i => i = face

def CoreRodPaletteKind.IsBoundedAxis : CoreRodPaletteKind → Fin 4 → Prop
  | .core _, _ => True
  | .rod _ run, i => i ≠ run

theorem CoreRodPalette.cut_axis_tube {B : HalfOpenLatticeBox 4} {center : Site 4}
    {extent pitch clearance : ℤ} {slot : ℕ} {kind : CoreRodPaletteKind}
    (h : CoreRodPalette B center extent pitch clearance slot kind) (i : Fin 4)
    (hi : kind.IsCutAxis i) : center i - extent ≤ B.lower i ∧ B.upper i ≤ center i + extent := by
  cases kind with
  | core cuts => exact h.cut_tube i hi
  | rod face run => cases hi; exact h.face_tube

theorem CoreRodPalette.free_axis_lane {B : HalfOpenLatticeBox 4} {center : Site 4}
    {extent pitch clearance : ℤ} {slot : ℕ} {kind : CoreRodPaletteKind}
    (h : CoreRodPalette B center extent pitch clearance slot kind) (i : Fin 4)
    (hb : kind.IsBoundedAxis i) (hi : ¬ kind.IsCutAxis i) :
    ∃ side, InProtectedLane B center pitch clearance slot side i := by
  cases kind with
  | core cuts => exact ⟨h.side i, h.free_lane i hi⟩
  | rod face run => exact ⟨h.side i, h.free_lane i hi hb⟩

theorem ActualProtectedPositivePacket.bounded_axis_fragment_boundary_gaps
    {nearFactor gap A R extent pitch clearance slots slot guard : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {anchor : Site 4} {kind : CoreRodPaletteKind}
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance anchor slot kind)
    (hs : slot < slots) (hfactor : 2 * (A + R) ≤ nearFactor)
    (hguard : guard ≤ clearance) (hcut : extent + guard ≤ gap)
    (hbudget : paletteTubeRadius slots pitch clearance + guard ≤ gap)
    (hcross : ∀ k i, kind.IsCutAxis i → (T.packet.box k).lower i ≤ T.center i ∧ T.center i ≤ (T.packet.box k).upper i)
    (k : Fin T.packet.count) (owner : Site 4)
    (hne : ∃ z, z ∈ (T.packet.box k).cells ∧ z ∈ (F.boxAt x owner).cells)
    (i : Fin 4) (hi : kind.IsBoundedAxis i) :
    let fragment := literalBoxIntersection (T.packet.box k) (F.boxAt x owner)
    (fragment.lower i = (F.boxAt x owner).lower i ∨
      (guard : ℤ) ≤ fragment.lower i - (F.boxAt x owner).lower i) ∧
    (fragment.upper i = (F.boxAt x owner).upper i ∨
      (guard : ℤ) ≤ (F.boxAt x owner).upper i - fragment.upper i) := by
  obtain ⟨z, hzB, hzH⟩ := hne
  have he : F.boxAt x z = F.boxAt x owner := F.boxAt_agrees_on_box x hzH
  have howner : F.boxAt x owner ∈ nearbyAssignedBoxes F x (A + R) anchor :=
    he ▸ nearbyAssignedBoxes_mem F x (A + R) anchor z ((T.near k z hzB).mono (by nlinarith))
  have hc := actualEndpointLevels_mono_radius F x anchor (show A ≤ A + R by omega) i (T.levels i)
  have hLower : (F.boxAt x owner).lower i ∈ actualEndpointLevels F x (A + R) anchor i :=
    (mem_actualEndpointLevels F x (A + R) anchor i _).mpr ⟨_, howner, Or.inl rfl⟩
  have hUpper : (F.boxAt x owner).upper i ∈ actualEndpointLevels F x (A + R) anchor i :=
    (mem_actualEndpointLevels F x (A + R) anchor i _).mpr ⟨_, howner, Or.inr rfl⟩
  have hl : (F.boxAt x owner).lower i ≠ T.center i → (gap : ℤ) < |(F.boxAt x owner).lower i - T.center i| :=
    fun hn => actualEndpointLevels_separated F x (A + R) anchor hfactor i hLower hc hn
  have hu : (F.boxAt x owner).upper i ≠ T.center i → (gap : ℤ) < |(F.boxAt x owner).upper i - T.center i| :=
    fun hn => actualEndpointLevels_separated F x (A + R) anchor hfactor i hUpper hc hn
  by_cases hci : kind.IsCutAxis i
  · apply centered_interval_clipped_boundary_gaps _ _ _ _ _ _ _ _
      ((T.packet.palette k).cut_axis_tube i hci) (hcross k i hci) hl hu
    exact_mod_cast hcut
  · obtain ⟨side, hLane⟩ := (T.packet.palette k).free_axis_lane i hi hci
    exact hLane.clipped_boundary_gaps hs (by have hz := hzB i; omega) hguard _ _ hl hu hbudget

end ContinuousRectangleTilings
