import Theorems.RectangleTilingsProtectedArrayGridStrips
import Theorems.RectangleTilingsArrayStageWholeBase

/-! Cut periodic guard bands out of an array row and positively restore them
after the interior has emitted its literal ports. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open HalfOpenLatticeBox

def guardedArrayStripCore (B : HalfOpenLatticeBox 3) (axis : Fin 3) (rim : ℕ) :
    HalfOpenLatticeBox 3 :=
  B.axisSlab axis (B.lower axis + (rim : ℤ)) (B.upper axis - (rim : ℤ))

theorem guardedArrayStripCore_width (B : HalfOpenLatticeBox 3) (axis j : Fin 3) (rim : ℕ) :
    (guardedArrayStripCore B axis rim).upper j - (guardedArrayStripCore B axis rim).lower j =
      B.upper j - B.lower j - if j = axis then 2 * (rim : ℤ) else 0 := by
  by_cases h : j = axis
  · subst j
    simp only [guardedArrayStripCore, axisSlab, Function.update_self, if_true]
    omega
  · simp only [guardedArrayStripCore, axisSlab, Function.update_of_ne h, if_neg h, sub_zero]

theorem guardedArrayStripCore_nested (B : HalfOpenLatticeBox 3) (axis : Fin 3) (rim : ℕ)
    (hB : ∀ j, B.lower j ≤ B.upper j) (hWidth : 2 * (rim : ℤ) ≤ B.upper axis - B.lower axis) :
    (guardedArrayStripCore B axis rim).IsNestedIn B := by
  intro j
  by_cases h : j = axis
  · subst j
    have hr : (0 : ℤ) ≤ (rim : ℤ) := Int.natCast_nonneg _
    simp only [guardedArrayStripCore, axisSlab, Function.update_self]
    exact ⟨by omega, by omega, by omega⟩
  · simp only [guardedArrayStripCore, axisSlab, Function.update_of_ne h, le_refl, true_and, and_true]
    exact hB j

theorem guardedArrayStripCore_periodic (M : ℕ+) (B : HalfOpenLatticeBox 3) (axis : Fin 3) (rim : ℕ)
    (hRim : (M : ℤ) ∣ (rim : ℤ)) (hB : ∀ j, (M : ℤ) ∣ B.upper j - B.lower j) (j : Fin 3) :
    (M : ℤ) ∣ (guardedArrayStripCore B axis rim).upper j - (guardedArrayStripCore B axis rim).lower j := by
  rw [guardedArrayStripCore_width]
  split
  · exact dvd_sub (hB j) (dvd_mul_of_dvd_right hRim _)
  · simpa only [sub_zero] using hB j

theorem guardedArrayStripCore_margin (B : HalfOpenLatticeBox 3) (axis : Fin 3) (rim : ℕ)
    (F : HalfOpenLatticeBox 3) (gap : ℕ)
    (h : ∀ j, B.lower j + ((rim + gap : ℕ) : ℤ) ≤ F.lower j ∧
      F.upper j + ((rim + gap : ℕ) : ℤ) ≤ B.upper j) (j : Fin 3) :
    (guardedArrayStripCore B axis rim).lower j + (gap : ℤ) ≤ F.lower j ∧
      F.upper j + (gap : ℤ) ≤ (guardedArrayStripCore B axis rim).upper j := by
  have hj := h j
  push_cast at hj
  by_cases ht : j = axis
  · subst j
    simp only [guardedArrayStripCore, axisSlab, Function.update_self]
    exact ⟨by omega, by omega⟩
  · have hr : (0 : ℤ) ≤ (rim : ℤ) := Int.natCast_nonneg _
    simp only [guardedArrayStripCore, axisSlab, Function.update_of_ne ht]
    exact ⟨by omega, by omega⟩

theorem guardedArrayStripCore_opposite_margin (B : HalfOpenLatticeBox 3) (axis : Fin 3)
    (rim : ℕ) (F G : HalfOpenLatticeBox 3) (hF : F.IsNestedIn (guardedArrayStripCore B axis rim))
    (hG : G.IsNestedIn (guardedArrayStripCore B axis rim)) :
    B.lower axis + (rim : ℤ) ≤ F.lower axis ∧ G.upper axis + (rim : ℤ) ≤ B.upper axis := by
  have hf := (hF axis).1
  have hg := (hG axis).2.2
  simp only [guardedArrayStripCore, axisSlab, Function.update_self] at hf hg
  exact ⟨hf, by omega⟩

theorem guardedArrayStrips_separated (B : HalfOpenLatticeBox 3) (axis : Fin 3)
    (rim width : ℕ) (s t : ℕ) (hst : s ≠ t) (G : ℤ) (hG : G ≤ (rim : ℤ))
    (F C : HalfOpenLatticeBox 3) (hF : F.IsNestedIn (guardedArrayStripCore (arrayGridStrip B axis width s) axis rim))
    (hC : C.IsNestedIn (arrayGridStrip B axis width t)) :
    F.SeparatedBy C G := by
  refine ⟨axis, ?_⟩
  have hr1 := (guardedArrayStripCore_opposite_margin _ _ _ F F hF hF).1
  have hr2 := (guardedArrayStripCore_opposite_margin _ _ _ F F hF hF).2
  have hs1 := (hC axis).1
  have hs2 := (hC axis).2.2
  rw [arrayGridStrip_lower] at hr1 hs1
  rw [arrayGridStrip_upper] at hr2 hs2
  have hw : (0 : ℤ) ≤ (width : ℤ) := Int.natCast_nonneg _
  rcases lt_or_gt_of_ne hst with ht | ht
  · left
    have hCast : (s : ℤ) + 1 ≤ (t : ℤ) := by omega
    have h := mul_le_mul_of_nonneg_right hCast hw
    omega
  · right
    have hCast : (t : ℤ) + 1 ≤ (s : ℤ) := by omega
    have h := mul_le_mul_of_nonneg_right hCast hw
    omega

theorem guardedArrayStripCore_positive_rims {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (start : ℤ) (H : ℕ) (hH : (M : ℕ) ∣ H)
    (B : HalfOpenLatticeBox 3) (axis : Fin 3) (rim : ℕ) (hRim : (M : ℤ) ∣ (rim : ℤ))
    (hB : ∀ j, B.lower j ≤ B.upper j) (hWidth : 2 * (rim : ℤ) ≤ B.upper axis - B.lower axis)
    (hDiv : ∀ j, (M : ℤ) ∣ B.upper j - B.lower j) :
    FiniteRegionTiling P (extrudedRegion movie start H (B.finsetCells \ (guardedArrayStripCore B axis rim).finsetCells)) := by
  classical
  obtain ⟨R, hR, _, _⟩ := hP 0 1 (by decide) 2 2 Nat.prime_two Nat.prime_two
  have hpR : deleteAxisBox movie R ∈ deleteAxisPalette P movie :=
    Finset.mem_image.mpr ⟨R, hR, rfl⟩
  let S : ↥(deleteAxisPalette P movie) := ⟨deleteAxisBox movie R, hpR⟩
  have hS (j : Fin 3) : (S.val j : ℤ) ∣ (M : ℤ) := by
    have hd := hM R hR (movie.succAbove j)
    exact_mod_cast hd
  let a := B.lower axis
  let b := B.lower axis + (rim : ℤ)
  let c := B.upper axis - (rim : ℤ)
  let d := B.upper axis
  have hr : (0 : ℤ) ≤ (rim : ℤ) := Int.natCast_nonneg _
  have hab : a ≤ b := by dsimp only [a, b]; omega
  have hbc : b ≤ c := by dsimp only [b, c]; omega
  have hcd : c ≤ d := by dsimp only [c, d]; omega
  have slab (u v : ℤ) (huv : u ≤ v) (hPer : (M : ℤ) ∣ v - u) :
      FiniteRegionTiling P (extrudedRegion movie start H (B.axisSlab axis u v).finsetCells) := by
    rw [extrudedRegion_box]
    obtain ⟨T, _, hDis, hCov⟩ := exists_extrudedCarrierGridTiling P movie start H
      (fun R hR => (hM R hR movie).trans hH) S (B.axisSlab axis u v)
      (fun j => by
        by_cases hj : j = axis
        · subst j; simpa only [axisSlab, Function.update_self] using huv
        · simpa only [axisSlab, Function.update_of_ne hj] using hB j)
      (fun j => (hS j).trans (by
        by_cases hj : j = axis
        · subst j; simpa only [axisSlab, Function.update_self] using hPer
        · simpa only [axisSlab, Function.update_of_ne hj] using hDiv j))
    exact ⟨T, hDis, hCov⟩
  have hl : (M : ℤ) ∣ b - a := by simpa only [a, b, add_sub_cancel_left] using hRim
  have hh : (M : ℤ) ∣ d - c := by simpa only [c, d, sub_sub_cancel] using hRim
  have hSplit : B.finsetCells \ (guardedArrayStripCore B axis rim).finsetCells =
      (B.axisSlab axis a b).finsetCells ∪ (B.axisSlab axis c d).finsetCells := by
    ext u
    have hu := B.mem_axisSlab_finsetCells axis a d u
    rw [show B.axisSlab axis a d = B from B.axisSlab_eq_self axis] at hu
    simp only [guardedArrayStripCore, Finset.mem_sdiff, Finset.mem_union, mem_axisSlab_finsetCells, hu]
    change (_ ∧ ¬ (b ≤ u axis ∧ u axis < c ∧ _)) ↔ _
    constructor
    · rintro ⟨⟨ha, hd, hOther⟩, h⟩
      by_cases hb : u axis < b
      · exact Or.inl ⟨ha, hb, hOther⟩
      · exact Or.inr ⟨by by_contra hc; exact h ⟨le_of_not_gt hb, lt_of_not_ge hc, hOther⟩, hd, hOther⟩
    · rintro (⟨ha, hb, hOther⟩ | ⟨hc, hd, hOther⟩)
      · exact ⟨⟨ha, hb.trans_le (hbc.trans hcd), hOther⟩, fun h => (not_lt_of_ge h.1) hb⟩
      · exact ⟨⟨hab.trans (hbc.trans hc), hd, hOther⟩, fun h => (not_lt_of_ge hc) h.2.1⟩
  have hDis : Disjoint (B.axisSlab axis a b).finsetCells (B.axisSlab axis c d).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact (not_lt_of_ge (hbc.trans ((B.mem_axisSlab_finsetCells axis c d u).mp hv).1))
      ((B.mem_axisSlab_finsetCells axis a b u).mp hu).2.1
  have hUnion : extrudedRegion movie start H ((B.axisSlab axis a b).finsetCells ∪
      (B.axisSlab axis c d).finsetCells) =
      extrudedRegion movie start H (B.axisSlab axis a b).finsetCells ∪
      extrudedRegion movie start H (B.axisSlab axis c d).finsetCells := by
    ext u
    simp only [mem_extrudedRegion, Finset.mem_union]
    tauto
  rw [hSplit, hUnion]
  exact (slab a b hab hl).union (slab c d hcd hh) (extrudedRegion_disjoint movie start H hDis)

end ContinuousRectangleTilings.ProjectedArray

