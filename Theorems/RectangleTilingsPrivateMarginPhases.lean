import Theorems.RectangleTilingsRegularCutPhase

/-! Choose a private margin phase separated from both boundary-origin endpoint grids. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

private theorem seven_phase_choice (j : Fin 7) :
    ∃ t : Fin 7, 0 < t.val ∧ ∀ k : Fin 5,
      let z : ℤ := (k.val : ℤ) - 2
      (j.val : ℤ) - t.val + 7 * z ≠ 0 ∧ (j.val : ℤ) - t.val + 7 * z ≠ -1 ∧
      (j.val : ℤ) - 2 * t.val + 7 * z ≠ 0 ∧ (j.val : ℤ) - 2 * t.val + 7 * z ≠ -1 := by
  exact (by decide : ∀ j : Fin 7, ∃ t : Fin 7, 0 < t.val ∧ ∀ k : Fin 5,
    let z : ℤ := (k.val : ℤ) - 2
    (j.val : ℤ) - t.val + 7 * z ≠ 0 ∧ (j.val : ℤ) - t.val + 7 * z ≠ -1 ∧
    (j.val : ℤ) - 2 * t.val + 7 * z ≠ 0 ∧ (j.val : ℤ) - 2 * t.val + 7 * z ≠ -1) j

theorem exists_seven_separated_phase (j : Fin 7) :
    ∃ t : Fin 7, 0 < t.val ∧ ∀ k : ℤ,
      (j.val : ℤ) - t.val + 7 * k ≠ 0 ∧ (j.val : ℤ) - t.val + 7 * k ≠ -1 ∧
      (j.val : ℤ) - 2 * t.val + 7 * k ≠ 0 ∧ (j.val : ℤ) - 2 * t.val + 7 * k ≠ -1 := by
  obtain ⟨t, ht, hFinite⟩ := seven_phase_choice j
  refine ⟨t, ht, fun k => ?_⟩
  have hj := j.isLt
  have ht' := t.isLt
  by_cases hk : -2 ≤ k ∧ k ≤ 2
  · let index : Fin 5 := ⟨(k + 2).toNat, by omega⟩
    have he : (index.val : ℤ) - 2 = k := by
      change (((k + 2).toNat : ℤ) - 2) = k
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    simpa only [he] using hFinite index
  · exact ⟨by omega, by omega, by omega, by omega⟩

private theorem scaled_add_abs_ge (step remainder c : ℤ) (hStep : 0 < step)
    (hRLo : 0 ≤ remainder) (hRHi : remainder < step) (hC : c ≠ 0) (hCN : c ≠ -1) :
    step ≤ |c * step + remainder| := by
  by_cases hc : 1 ≤ c
  · have hm := mul_le_mul_of_nonneg_right hc hStep.le
    have hl : step ≤ c * step + remainder := by simpa only [one_mul] using hm.trans (le_add_of_nonneg_right hRLo)
    exact hl.trans (le_abs_self _)
  · have hc' : c ≤ -2 := by omega
    have hm := mul_le_mul_of_nonneg_right hc' hStep.le
    have hn : step ≤ -(c * step + remainder) := by omega
    exact hn.trans (by simpa only [abs_neg] using le_abs_self (-(c * step + remainder)))

private theorem scaled_abs_ge (step c : ℤ) (hStep : 0 < step) (hC : c ≠ 0) : step ≤ |c * step| := by
  have hc : 1 ≤ |c| := Int.one_le_abs hC
  have hh := mul_le_mul_of_nonneg_right hc hStep.le
  simpa only [one_mul, abs_mul, abs_of_pos hStep] using hh

/-- A factor-seven coarse scale admits a margin within two coarse
periods of any prescribed lower bound. The native-grid phase, private
column phase, and opposite spine endpoint phase are pairwise separated. -/
theorem exists_private_margin_phase (step base : ℕ) (hStep : 0 < step) (width : ℤ) :
    ∃ margin : ℕ, base ≤ margin ∧ margin ≤ base + 2 * (7 * step) ∧
      (∀ k : ℤ, (step : ℤ) ≤ |(margin : ℤ) - k * ((7 * step : ℕ) : ℤ)|) ∧
      (∀ k : ℤ, (step : ℤ) ≤ |width - margin - k * ((7 * step : ℕ) : ℤ)|) ∧
      (∀ k : ℤ, (step : ℤ) ≤ |width - 2 * (margin : ℤ) - k * ((7 * step : ℕ) : ℤ)|) := by
  let mesh := 7 * step
  have hMesh : 0 < mesh := by dsimp only [mesh]; omega
  have hStepInt : (0 : ℤ) < step := Int.natCast_pos.mpr hStep
  let z : ℤ := width / (step : ℤ)
  let remainder : ℤ := width % (step : ℤ)
  let quotient : ℤ := z / 7
  let j : Fin 7 := ⟨(z % 7).toNat, by
    have hLo := Int.emod_nonneg z (by omega : (7 : ℤ) ≠ 0)
    have hHi := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < 7)
    omega⟩
  have hJ : (j.val : ℤ) = z % 7 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  obtain ⟨t, ht, hChoice⟩ := exists_seven_separated_phase j
  let block := base / mesh + 1
  let margin := mesh * block + t.val * step
  have hMarginCast : (margin : ℤ) = ((7 * step : ℕ) : ℤ) * (block : ℤ) + (t.val : ℤ) * (step : ℤ) := by
    simp only [margin, mesh, Nat.cast_add, Nat.cast_mul]
  have hBaseEq := Nat.mod_add_div base mesh
  have hModLt := Nat.mod_lt base hMesh
  have hBlock : mesh * block = mesh * (base / mesh) + mesh := by dsimp only [block]; ring
  have hTSmall : t.val * step ≤ 6 * step := Nat.mul_le_mul_right step (by have hh := t.isLt; omega)
  have hLower : base ≤ margin := by dsimp only [margin]; rw [hBlock]; omega
  have hUpper : margin ≤ base + 2 * mesh := by dsimp only [margin]; rw [hBlock]; dsimp only [mesh] at *; omega
  have hRLo : 0 ≤ remainder := Int.emod_nonneg _ hStepInt.ne'
  have hRHi : remainder < (step : ℤ) := Int.emod_lt_of_pos _ hStepInt
  have hWidth : width = (7 * quotient + (j.val : ℤ)) * (step : ℤ) + remainder := by
    have hw := Int.emod_add_mul_ediv width (step : ℤ)
    have hz := Int.emod_add_mul_ediv z 7
    rw [← hJ] at hz
    change remainder + (step : ℤ) * z = width at hw
    change (j.val : ℤ) + 7 * quotient = z at hz
    rw [← hw, ← hz]
    ring
  refine ⟨margin, hLower, hUpper, ?_, ?_, ?_⟩
  · intro k
    have hn : (t.val : ℤ) + 7 * ((block : ℤ) - k) ≠ 0 := by have hT := t.isLt; omega
    have he : (margin : ℤ) - k * ((7 * step : ℕ) : ℤ) =
        ((t.val : ℤ) + 7 * ((block : ℤ) - k)) * (step : ℤ) := by rw [hMarginCast]; push_cast; ring
    rw [he]
    exact scaled_abs_ge _ _ hStepInt hn
  · intro k
    obtain ⟨hn, hn', _, _⟩ := hChoice (quotient - block - k)
    have he : width - (margin : ℤ) - k * ((7 * step : ℕ) : ℤ) =
        ((j.val : ℤ) - t.val + 7 * (quotient - block - k)) * (step : ℤ) + remainder := by
      rw [hWidth, hMarginCast]
      push_cast
      ring
    rw [he]
    exact scaled_add_abs_ge _ _ _ hStepInt hRLo hRHi hn hn'
  · intro k
    obtain ⟨_, _, hn, hn'⟩ := hChoice (quotient - 2 * (block : ℤ) - k)
    have he : width - 2 * (margin : ℤ) - k * ((7 * step : ℕ) : ℤ) =
        ((j.val : ℤ) - 2 * t.val + 7 * (quotient - 2 * (block : ℤ) - k)) * (step : ℤ) + remainder := by
      rw [hWidth, hMarginCast]
      push_cast
      ring
    rw [he]
    exact scaled_add_abs_ge _ _ _ hStepInt hRLo hRHi hn hn'

end ContinuousRectangleTilings.PrivateWrapper
