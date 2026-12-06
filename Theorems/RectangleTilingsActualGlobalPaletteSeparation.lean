import Theorems.RectangleTilingsActualCompactRequests

/-!
# Global separation at actual, possibly different, coarse levels

The private palettes need not share a junction or a chart. Equal base levels
use distinct private indices; different actual base levels use regulated
separation. A common intersection supplies the required nearby-anchor bound.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

def paletteTubeRadius (slots pitch clearance : ℕ) : ℕ := clearance + slots * pitch

theorem InProtectedLane.bounded_tube {d : ℕ} {B : HalfOpenLatticeBox d} {center : Site d}
    {slots pitch clearance s : ℕ} {side : Bool} {i : Fin d}
    (h : InProtectedLane B center (pitch : ℤ) (clearance : ℤ) s side i) (hs : s < slots) :
    center i - (paletteTubeRadius slots pitch clearance : ℤ) ≤ B.lower i ∧
      B.upper i ≤ center i + (paletteTubeRadius slots pitch clearance : ℤ) := by
  have hs' : (s : ℤ) + 1 ≤ (slots : ℤ) := by omega
  have hp : 0 ≤ (pitch : ℤ) := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_right hs' hp
  have hl : 0 ≤ (s : ℤ) * (pitch : ℤ) := mul_nonneg (Nat.cast_nonneg _) hp
  have hc : 0 ≤ (clearance : ℤ) := Nat.cast_nonneg _
  rcases h with ⟨hlo, hhi⟩
  simp only [paletteTubeRadius, Nat.cast_add, Nat.cast_mul]
  cases side <;> simp only [protectedLaneLower, Bool.false_eq_true, if_false, if_true] at hlo hhi
  all_goals constructor <;> nlinarith

theorem HalfOpenLatticeBox.separatedOnAxis_of_two_tubes {d : ℕ}
    {B C : HalfOpenLatticeBox d} (i : Fin d) (a b e₁ e₂ : ℤ)
    (hB : a - e₁ ≤ B.lower i ∧ B.upper i ≤ a + e₁)
    (hC : b - e₂ ≤ C.lower i ∧ C.upper i ≤ b + e₂)
    (hsep : e₁ + e₂ ≤ |a - b|) : B.SeparatedOnAxis C i := by
  by_cases hab : a ≤ b
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)] at hsep
    exact Or.inl (by omega)
  · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hab))] at hsep
    exact Or.inr (by omega)

theorem global_cut_lane_separated {d : ℕ} {B C : HalfOpenLatticeBox d} {a b : Site d}
    {extent slots pitch clearance gap s : ℕ} {side : Bool} {i : Fin d}
    (hB : a i - (extent : ℤ) ≤ B.lower i ∧ B.upper i ≤ a i + (extent : ℤ))
    (hC : InProtectedLane C b (pitch : ℤ) (clearance : ℤ) s side i)
    (hs : s < slots) (hclear : extent ≤ clearance)
    (hbudget : extent + 2 * paletteTubeRadius slots pitch clearance ≤ gap)
    (hsep : a i ≠ b i → (gap : ℤ) < |a i - b i|) : B.SeparatedOnAxis C i := by
  by_cases he : a i = b i
  · have hC' : InProtectedLane C a (pitch : ℤ) (clearance : ℤ) s side i := by
      simpa only [InProtectedLane, he] using hC
    exact tube_separated_from_protectedLane hB hC' (Nat.cast_nonneg _) (by exact_mod_cast hclear)
  · apply HalfOpenLatticeBox.separatedOnAxis_of_two_tubes i (a i) (b i)
      (extent : ℤ) (paletteTubeRadius slots pitch clearance : ℤ) hB (hC.bounded_tube hs)
    have hb : (extent : ℤ) + 2 * (paletteTubeRadius slots pitch clearance : ℤ) ≤ gap := by
      exact_mod_cast hbudget
    have hr : (0 : ℤ) ≤ paletteTubeRadius slots pitch clearance := Nat.cast_nonneg _
    have h := hsep he
    omega

theorem global_lane_lane_separated {d : ℕ} {B C : HalfOpenLatticeBox d} {a b : Site d}
    {extent slots pitch clearance gap s t : ℕ} {side₁ side₂ : Bool} {i : Fin d}
    (hB : InProtectedLane B a (pitch : ℤ) (clearance : ℤ) s side₁ i)
    (hC : InProtectedLane C b (pitch : ℤ) (clearance : ℤ) t side₂ i)
    (hs : s < slots) (ht : t < slots) (hst : s ≠ t)
    (hbudget : extent + 2 * paletteTubeRadius slots pitch clearance ≤ gap)
    (hsep : a i ≠ b i → (gap : ℤ) < |a i - b i|) : B.SeparatedOnAxis C i := by
  by_cases he : a i = b i
  · have hC' : InProtectedLane C a (pitch : ℤ) (clearance : ℤ) t side₂ i := by
      simpa only [InProtectedLane, he] using hC
    exact hB.separated_of_ne_slot hC' (Nat.cast_nonneg _) (Nat.cast_nonneg _) hst
  · apply HalfOpenLatticeBox.separatedOnAxis_of_two_tubes i (a i) (b i)
      (paletteTubeRadius slots pitch clearance : ℤ) (paletteTubeRadius slots pitch clearance : ℤ)
      (hB.bounded_tube hs) (hC.bounded_tube ht)
    have hb : (extent : ℤ) + 2 * (paletteTubeRadius slots pitch clearance : ℤ) ≤ gap := by
      exact_mod_cast hbudget
    have he0 : (0 : ℤ) ≤ extent := Nat.cast_nonneg _
    have h := hsep he
    omega

theorem coreRodPalette_disjoint_of_level_separation
    {B C : HalfOpenLatticeBox 4} {a b : Site 4}
    {extent slots pitch clearance gap s t : ℕ} {kind₁ kind₂ : CoreRodPaletteKind}
    (hB : CoreRodPalette B a (extent : ℤ) (pitch : ℤ) (clearance : ℤ) s kind₁)
    (hC : CoreRodPalette C b (extent : ℤ) (pitch : ℤ) (clearance : ℤ) t kind₂)
    (hvalid : kind₂.IsProper) (hs : s < slots) (ht : t < slots) (hst : s ≠ t)
    (hclear : extent ≤ clearance)
    (hbudget : extent + 2 * paletteTubeRadius slots pitch clearance ≤ gap)
    (hsep : ∀ i, a i ≠ b i → (gap : ℤ) < |a i - b i|) : Disjoint B.cells C.cells := by
  cases kind₁ with
  | core cuts₁ =>
    cases kind₂ with
    | core cuts₂ =>
      apply core_core_disjoint cuts₁ cuts₂ hvalid
      · intro i hi hj
        exact global_cut_lane_separated (hB.cut_tube i hi) (hC.free_lane i hj) ht hclear hbudget (hsep i)
      · intro i hi hj
        exact global_lane_lane_separated (hB.free_lane i hi) (hC.free_lane i hj) hs ht hst hbudget (hsep i)
    | rod face run =>
      apply core_rod_disjoint cuts₁ face run
      · intro i hi hf hr
        exact global_cut_lane_separated (hB.cut_tube i hi) (hC.free_lane i hf hr) ht hclear hbudget (hsep i)
      · intro i hi hf hr
        exact global_lane_lane_separated (hB.free_lane i hi) (hC.free_lane i hf hr) hs ht hst hbudget (hsep i)
  | rod face₁ run₁ =>
    cases kind₂ with
    | core cuts₂ =>
      apply Disjoint.symm
      apply core_rod_disjoint cuts₂ face₁ run₁
      · intro i hi hf hr
        apply global_cut_lane_separated (hC.cut_tube i hi) (hB.free_lane i hf hr) hs hclear hbudget
        intro hne
        simpa only [abs_sub_comm] using hsep i hne.symm
      · intro i hi hf hr
        apply global_lane_lane_separated (hC.free_lane i hi) (hB.free_lane i hf hr) ht hs hst.symm hbudget
        intro hne
        simpa only [abs_sub_comm] using hsep i hne.symm
    | rod face₂ run₂ =>
      apply rod_rod_disjoint face₁ run₁ face₂ run₂
      · intro hf hr
        exact global_cut_lane_separated hB.face_tube (hC.free_lane face₁ hf hr) ht hclear hbudget (hsep face₁)
      · intro i hf hr hf' hr'
        exact global_lane_lane_separated (hB.free_lane i hf hr) (hC.free_lane i hf' hr') hs ht hst hbudget (hsep i)

theorem actualEndpointLevels_pair_separated {d nearFactor gap A C : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (p q : Site d)
    (hpq : CoordinateDistLE (C * F.scale) q p) (hfactor : 2 * A + C ≤ nearFactor)
    (i : Fin d) {a b : ℤ} (ha : a ∈ actualEndpointLevels F x A p i)
    (hb : b ∈ actualEndpointLevels F x A q i) (hne : a ≠ b) : (gap : ℤ) < |a - b| := by
  obtain ⟨B, hB, ha⟩ := (mem_actualEndpointLevels F x A p i a).mp ha
  obtain ⟨D, hD, hb⟩ := (mem_actualEndpointLevels F x A q i b).mp hb
  obtain ⟨u, hu, hup⟩ := nearbyAssignedBoxes_site_witness F x A p hB
  obtain ⟨v, hv, hvq⟩ := nearbyAssignedBoxes_site_witness F x A q hD
  have hclose : CoordinateDistLE (nearFactor * F.scale) v u :=
    (hvq.triangle (hpq.triangle hup.symm)).mono (by nlinarith)
  rw [← hu] at ha
  rw [← hv] at hb
  exact F.boxAt_levels_separated x hclose ha hb hne

/-- Local private-index coloring and the actual endpoint predicate imply
global geometric disjointness, with no common-center hypothesis. -/
theorem actual_coreRodPalette_disjoint
    {nearFactor gap A R extent slots pitch clearance s t : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {B C : HalfOpenLatticeBox 4} {a b p q : Site 4} {kind₁ kind₂ : CoreRodPaletteKind}
    (hB : CoreRodPalette B a (extent : ℤ) (pitch : ℤ) (clearance : ℤ) s kind₁)
    (hC : CoreRodPalette C b (extent : ℤ) (pitch : ℤ) (clearance : ℤ) t kind₂)
    (hvalid : kind₂.IsProper) (hs : s < slots) (ht : t < slots)
    (hlevelsB : ∀ i, a i ∈ actualEndpointLevels F x A p i)
    (hlevelsC : ∀ i, b i ∈ actualEndpointLevels F x A q i)
    (hnearB : ∀ z ∈ B.cells, CoordinateDistLE (R * F.scale) z p)
    (hnearC : ∀ z ∈ C.cells, CoordinateDistLE (R * F.scale) z q)
    (hindices : CoordinateDistLE ((2 * R) * F.scale) q p → s ≠ t)
    (hfactor : 2 * A + 2 * R ≤ nearFactor) (hclear : extent ≤ clearance)
    (hbudget : extent + 2 * paletteTubeRadius slots pitch clearance ≤ gap) :
    Disjoint B.cells C.cells := by
  apply Set.disjoint_left.mpr
  intro z hzB hzC
  have hpq : CoordinateDistLE ((2 * R) * F.scale) q p :=
    ((hnearC z hzC).symm.triangle (hnearB z hzB)).mono (by nlinarith)
  have hsep (i : Fin 4) (hne : a i ≠ b i) : (gap : ℤ) < |a i - b i| :=
    actualEndpointLevels_pair_separated F x p q hpq hfactor i (hlevelsB i) (hlevelsC i) hne
  exact Set.disjoint_left.mp (coreRodPalette_disjoint_of_level_separation hB hC hvalid hs ht
    (hindices hpq) hclear hbudget hsep) hzB hzC

end ContinuousRectangleTilings
