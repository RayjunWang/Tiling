import Theorems.RectangleTilingsSeparatedPeriodicCutRoster
import Theorems.RectangleTilingsCohortCutGeometry

/-! Phase-preserving asymmetric collars with a common spaced roster of
outer endpoints. Every inner body remains literal. -/

set_option autoImplicit false
set_option maxHeartbeats 5800000
noncomputable section

namespace ContinuousRectangleTilings

structure SpacedPeriodicEnclosureRoster {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3)
    (X : ι → HalfOpenLatticeBox 3) (fixed : Fin 3 → Finset ℤ) (M margin spacing budget : ℕ) where
  outer : ι → HalfOpenLatticeBox 3
  levels : Fin 3 → Finset ℤ
  keep_fixed : ∀ j, fixed j ⊆ levels j
  level_count : ∀ j, (levels j).card ≤ budget
  spaced : ∀ j, ∀ x ∈ levels j, ∀ y ∈ levels j, x < y → (spacing : ℤ) ≤ y - x
  enclosed : ∀ p ∈ I, (X p).IsNestedIn (outer p) ∧ (outer p).IsNestedIn B
  endpoints : ∀ p ∈ I, UsesCuts levels (outer p)
  lower_pad : ∀ p ∈ I, ∀ j,
    ((outer p).lower j = B.lower j ∧ (X p).lower j = B.lower j) ∨
    ((margin : ℤ) ≤ (X p).lower j - (outer p).lower j ∧
      (M : ℤ) ∣ (X p).lower j - (outer p).lower j)
  upper_pad : ∀ p ∈ I, ∀ j,
    ((outer p).upper j = B.upper j ∧ (X p).upper j = B.upper j) ∨
    ((margin : ℤ) ≤ (outer p).upper j - (X p).upper j ∧
      (M : ℤ) ∣ (outer p).upper j - (X p).upper j)
  growth : ∀ p ∈ I, ∀ j,
    let reach := margin + endpointAvoidanceWidth budget M spacing
    (X p).lower j - (outer p).lower j ≤ (reach : ℤ) ∧
      (outer p).upper j - (X p).upper j ≤ (reach : ℤ)

/-- Only the wall padding and its roster search consume physical room.
The original inner box's widths and all edge residues stay fixed. -/
theorem exists_spacedPeriodicEnclosureRoster {ι : Type} (I : Finset ι)
    (B : HalfOpenLatticeBox 3) (X : ι → HalfOpenLatticeBox 3)
    (fixed : Fin 3 → Finset ℤ) (M margin spacing budget : ℕ) (hM : 0 < M)
    (hCount : ∀ j, (fixed j).card + 2 * I.card ≤ budget)
    (hFixedGap : ∀ j, ∀ x ∈ fixed j, ∀ y ∈ fixed j, x < y → (spacing : ℤ) ≤ y - x)
    (hFaces : ∀ j, B.lower j ∈ fixed j ∧ B.upper j ∈ fixed j)
    (hInner : ∀ p ∈ I, (X p).IsNestedIn B)
    (hRoom : ∀ p ∈ I, ∀ j,
      let reach := margin + endpointAvoidanceWidth budget M spacing
      ((X p).lower j = B.lower j ∨ (reach : ℤ) ≤ (X p).lower j - B.lower j) ∧
      ((X p).upper j = B.upper j ∨ (reach : ℤ) ≤ B.upper j - (X p).upper j)) :
    Nonempty (SpacedPeriodicEnclosureRoster I B X fixed M margin spacing budget) := by
  classical
  let search := endpointAvoidanceWidth budget M spacing
  let reach := margin + search
  let keys (j : Fin 3) := (I.product (Finset.univ : Finset Bool)).filter fun p =>
    if p.2 then (X p.1).upper j ≠ B.upper j else (X p.1).lower j ≠ B.lower j
  let start (j : Fin 3) (p : ι × Bool) :=
    if p.2 then (X p.1).upper j + (margin : ℤ) else (X p.1).lower j - (reach : ℤ)
  let residue (j : Fin 3) (p : ι × Bool) := if p.2 then (X p.1).upper j else (X p.1).lower j
  have hKeys (j : Fin 3) : (fixed j).card + (keys j).card ≤ budget := by
    refine (Nat.add_le_add_left (Finset.card_filter_le _ _) _).trans ?_
    simpa [Nat.mul_comm] using hCount j
  have hRoster (j : Fin 3) := exists_separatedPeriodicCutRoster (keys j) (fixed j)
    (start j) (residue j) budget M spacing (hKeys j) hM
  choose cut hCut hKeep hApart using hRoster
  let lo (p : ι) (j : Fin 3) := if (X p).lower j = B.lower j then B.lower j else cut j (p, false)
  let hi (p : ι) (j : Fin 3) := if (X p).upper j = B.upper j then B.upper j else cut j (p, true)
  let box (p : ι) : HalfOpenLatticeBox 3 := ⟨lo p, hi p⟩
  let levels (j : Fin 3) := fixed j ∪ (keys j).image (cut j)
  have hLoKey (p : ι) (hp : p ∈ I) (j : Fin 3) (he : (X p).lower j ≠ B.lower j) :
      (p, false) ∈ keys j := by
    simp [keys, hp, he]
  have hHiKey (p : ι) (hp : p ∈ I) (j : Fin 3) (he : (X p).upper j ≠ B.upper j) :
      (p, true) ∈ keys j := by
    simp [keys, hp, he]
  have hLo (p : ι) (hp : p ∈ I) (j : Fin 3) :
      B.lower j ≤ lo p j ∧ lo p j ≤ (X p).lower j ∧ (X p).lower j - lo p j ≤ (reach : ℤ) ∧
      (lo p j = B.lower j ∧ (X p).lower j = B.lower j ∨
        (margin : ℤ) ≤ (X p).lower j - lo p j ∧ (M : ℤ) ∣ (X p).lower j - lo p j) := by
    by_cases he : (X p).lower j = B.lower j
    · simp [lo, he]
    · obtain ⟨hl, hu, hmod⟩ := hCut j (p, false) (hLoKey p hp j he)
      have room : (reach : ℤ) ≤ (X p).lower j - B.lower j := (hRoom p hp j).1.resolve_left he
      simp only [lo, if_neg he]
      change (X p).lower j - (reach : ℤ) ≤ cut j (p, false) at hl
      change cut j (p, false) < (X p).lower j - (reach : ℤ) + (search : ℤ) at hu
      change cut j (p, false) ≡ (X p).lower j [ZMOD (M : ℤ)] at hmod
      have hR : (reach : ℤ) = (margin : ℤ) + (search : ℤ) := Nat.cast_add _ _
      exact ⟨by omega, by omega, by omega, Or.inr ⟨by omega, Int.modEq_iff_dvd.mp hmod⟩⟩
  have hHi (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (X p).upper j ≤ hi p j ∧ hi p j ≤ B.upper j ∧ hi p j - (X p).upper j ≤ (reach : ℤ) ∧
      (hi p j = B.upper j ∧ (X p).upper j = B.upper j ∨
        (margin : ℤ) ≤ hi p j - (X p).upper j ∧ (M : ℤ) ∣ hi p j - (X p).upper j) := by
    by_cases he : (X p).upper j = B.upper j
    · simp [hi, he]
    · obtain ⟨hl, hu, hmod⟩ := hCut j (p, true) (hHiKey p hp j he)
      have room : (reach : ℤ) ≤ B.upper j - (X p).upper j := (hRoom p hp j).2.resolve_left he
      simp only [hi, if_neg he]
      change (X p).upper j + (margin : ℤ) ≤ cut j (p, true) at hl
      change cut j (p, true) < (X p).upper j + (margin : ℤ) + (search : ℤ) at hu
      change cut j (p, true) ≡ (X p).upper j [ZMOD (M : ℤ)] at hmod
      have hR : (reach : ℤ) = (margin : ℤ) + (search : ℤ) := Nat.cast_add _ _
      exact ⟨by omega, by omega, by omega, Or.inr ⟨by omega, Int.modEq_iff_dvd.mp hmod.symm⟩⟩
  refine ⟨{ outer := box
            levels := levels
            keep_fixed := fun j => Finset.subset_union_left
            level_count := fun j => (Finset.card_union_le _ _).trans
              ((Nat.add_le_add_left Finset.card_image_le _).trans (hKeys j))
            spaced := ?_
            enclosed := ?_
            endpoints := ?_
            lower_pad := fun p hp j => (hLo p hp j).2.2.2
            upper_pad := fun p hp j => (hHi p hp j).2.2.2
            growth := fun p hp j => ⟨(hLo p hp j).2.2.1, (hHi p hp j).2.2.1⟩ }⟩
  · intro j x hx y hy hxy
    rcases Finset.mem_union.mp hx with hxf | hxn <;> rcases Finset.mem_union.mp hy with hyf | hyn
    · exact hFixedGap j x hxf y hyf hxy
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hyn
      have habs := hKeep j q hq x hxf
      rw [abs_of_nonneg (sub_nonneg.mpr hxy.le)] at habs
      exact habs.le
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxn
      have habs := hKeep j p hp y hyf
      rw [abs_of_nonpos (sub_nonpos.mpr hxy.le)] at habs
      omega
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxn
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hyn
      have hpq : p ≠ q := fun he => (lt_irrefl _ (he ▸ hxy))
      have habs : (spacing : ℤ) < |cut j p - cut j q| := hApart j hp hq hpq
      rw [abs_of_nonpos (sub_nonpos.mpr hxy.le)] at habs
      omega
  · intro p hp
    constructor
    · intro j
      exact ⟨(hLo p hp j).2.1, (hInner p hp j).2.1, (hHi p hp j).1⟩
    · intro j
      exact ⟨(hLo p hp j).1, (hLo p hp j).2.1.trans ((hInner p hp j).2.1.trans (hHi p hp j).1),
        (hHi p hp j).2.1⟩
  · intro p hp j
    constructor
    · change lo p j ∈ levels j
      by_cases he : (X p).lower j = B.lower j
      · exact (show lo p j = B.lower j from if_pos he).symm ▸ Finset.mem_union_left _ (hFaces j).1
      · exact (show lo p j = cut j (p, false) from if_neg he).symm ▸
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hLoKey p hp j he))
    · change hi p j ∈ levels j
      by_cases he : (X p).upper j = B.upper j
      · exact (show hi p j = B.upper j from if_pos he).symm ▸ Finset.mem_union_left _ (hFaces j).2
      · exact (show hi p j = cut j (p, true) from if_neg he).symm ▸
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hHiKey p hp j he))


namespace SpacedPeriodicEnclosureRoster

variable {ι : Type} {I : Finset ι} {B : HalfOpenLatticeBox 3} {X : ι → HalfOpenLatticeBox 3}
  {fixed : Fin 3 → Finset ℤ} {M margin spacing budget : ℕ}
  (R : SpacedPeriodicEnclosureRoster I B X fixed M margin spacing budget)

theorem separatedFromInner {p : ι} (hp : p ∈ I) {Q : HalfOpenLatticeBox 3}
    (hQ : Q.IsNestedIn B) (hPos : ∀ j, Q.lower j < Q.upper j)
    (hOutside : Q.SeparatedBy (R.outer p) 0) :
    Q.SeparatedBy (X p) (margin : ℤ) := by
  obtain ⟨j, hLeft | hRight⟩ := hOutside
  · have hPad := R.lower_pad p hp j
    have hN := (hQ j).1
    have hP := hPos j
    refine ⟨j, Or.inl ?_⟩
    rcases hPad with ⟨hWall, _⟩ | ⟨hGap, _⟩ <;> omega
  · have hPad := R.upper_pad p hp j
    have hN := (hQ j).2.2
    have hP := hPos j
    refine ⟨j, Or.inr ?_⟩
    rcases hPad with ⟨hWall, _⟩ | ⟨hGap, _⟩ <;> omega

theorem outerSeparated {p q : ι} (hp : p ∈ I) (hq : q ∈ I) (gap : ℤ)
    (h : (X p).SeparatedBy (X q)
      (gap + 2 * ((margin + endpointAvoidanceWidth budget M spacing : ℕ) : ℤ))) :
    (R.outer p).SeparatedBy (R.outer q) gap := by
  obtain ⟨j, hLeft | hRight⟩ := h
  · have ha := (R.growth p hp j).2
    have hb := (R.growth q hq j).1
    exact ⟨j, Or.inl (by omega)⟩
  · have ha := (R.growth p hp j).1
    have hb := (R.growth q hq j).2
    exact ⟨j, Or.inr (by omega)⟩

end SpacedPeriodicEnclosureRoster

end ContinuousRectangleTilings
