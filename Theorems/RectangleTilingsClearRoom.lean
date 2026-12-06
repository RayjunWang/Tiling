import Theorems.RectangleTilingsFatFaceClearance

/-! A common private room can avoid a finite family of thin projections. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- Each obstacle needs a bounded width in only one direction. The
candidate rooms advance on every axis, so one obstacle rules out at most
one candidate. This also applies to projections of long rectangular rods. -/
theorem exists_clearRoom_of_bounded_side {d : ℕ} {ι : Type*} (B : HalfOpenLatticeBox d)
    (I : Finset ι) (H : ι → HalfOpenLatticeBox d) (bound side gap margin : ℕ)
    (hSmall : ∀ p ∈ I, ∃ j, (H p).upper j - (H p).lower j ≤ (bound : ℤ))
    (hWide : ∀ j, ((((I.card + 1) * (side + bound + 2 * gap) + 2 * margin : ℕ)) : ℤ) ≤
      B.upper j - B.lower j) :
    ∃ R : HalfOpenLatticeBox d, (∀ j, R.upper j - R.lower j = (side : ℤ)) ∧
      (∀ j, B.lower j + (margin : ℤ) ≤ R.lower j ∧ R.upper j + (margin : ℤ) ≤ B.upper j) ∧
      (∀ p ∈ I, R.SeparatedBy (H p) (gap : ℤ)) := by
  classical
  let pitch := side + bound + 2 * gap
  let position (k : Fin (I.card + 1)) (j : Fin d) := B.lower j + (margin : ℤ) + ((k.val * pitch : ℕ) : ℤ)
  let room (k : Fin (I.card + 1)) : HalfOpenLatticeBox d :=
    ⟨position k, fun j => position k j + (side : ℤ)⟩
  have hSize (k : Fin (I.card + 1)) (j : Fin d) : (room k).upper j - (room k).lower j = (side : ℤ) := by
    change position k j + (side : ℤ) - position k j = _
    omega
  have hMargin (k : Fin (I.card + 1)) (j : Fin d) :
      B.lower j + (margin : ℤ) ≤ (room k).lower j ∧ (room k).upper j + (margin : ℤ) ≤ B.upper j := by
    have hp : side ≤ pitch := by dsimp only [pitch]; omega
    have hh : k.val * pitch + side ≤ (I.card + 1) * pitch := by
      refine Nat.le_trans (Nat.add_le_add_left hp _) ?_
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right pitch (Nat.succ_le_of_lt k.isLt)
    have hw := hWide j
    change ((((I.card + 1) * pitch + 2 * margin : ℕ)) : ℤ) ≤ _ at hw
    have hc : ((k.val * pitch : ℕ) : ℤ) + (side : ℤ) ≤ (((I.card + 1) * pitch : ℕ) : ℤ) := by exact_mod_cast hh
    change B.lower j + (margin : ℤ) ≤ position k j ∧ position k j + (side : ℤ) + (margin : ℤ) ≤ B.upper j
    simp only [position, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hw hc ⊢
    constructor <;> omega
  have hGap {k l : Fin (I.card + 1)} (hkl : k < l) (j : Fin d) :
      (room k).upper j + (bound : ℤ) + 2 * (gap : ℤ) ≤ (room l).lower j := by
    have h := Nat.mul_le_mul_right pitch (Nat.succ_le_of_lt (show k.val < l.val from hkl))
    rw [Nat.succ_mul] at h
    have hc : ((k.val * pitch : ℕ) : ℤ) + (pitch : ℤ) ≤ ((l.val * pitch : ℕ) : ℤ) := by exact_mod_cast h
    have he : (pitch : ℤ) = (side : ℤ) + (bound : ℤ) + 2 * (gap : ℤ) := by simp [pitch]
    change position k j + (side : ℤ) + (bound : ℤ) + 2 * (gap : ℤ) ≤ position l j
    rw [he] at hc
    unfold position
    omega
  by_contra hExist
  have hHit (k : Fin (I.card + 1)) : ∃ p ∈ I, ¬ (room k).SeparatedBy (H p) (gap : ℤ) := by
    by_contra! h
    exact hExist ⟨room k, hSize k, hMargin k, h⟩
  choose blocked hMem hBad using hHit
  have hNoPair {k l : Fin (I.card + 1)} (hkl : k < l) (he : blocked k = blocked l) : False := by
    obtain ⟨j, hj⟩ := hSmall _ (hMem k)
    have hs := hGap hkl j
    have hk := hBad k
    have hl := hBad l
    rw [← he] at hl
    have hk' : ¬ ((room k).upper j + (gap : ℤ) ≤ (H (blocked k)).lower j) :=
      fun h => hk ⟨j, Or.inl h⟩
    have hl' : ¬ ((H (blocked k)).upper j + (gap : ℤ) ≤ (room l).lower j) :=
      fun h => hl ⟨j, Or.inr h⟩
    omega
  let chosen (k : Fin (I.card + 1)) : ↥I := ⟨blocked k, hMem k⟩
  have hInjective : Function.Injective chosen := by
    intro k l he
    have h := congrArg Subtype.val he
    rcases lt_trichotomy k l with hkl | hkl | hkl
    · exact (hNoPair hkl h).elim
    · exact hkl
    · exact (hNoPair hkl h.symm).elim
  have h := Fintype.card_le_of_injective chosen hInjective
  simp at h

end ContinuousRectangleTilings
