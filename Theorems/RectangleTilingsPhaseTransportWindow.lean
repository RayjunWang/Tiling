import Theorems.RectangleTilingsProcessorAlignment

/-! Literal normal intervals for terminal processor phases. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- Each residue phase has a central interval of whole period blocks.
An ambient face is retained when it already has the right phase. Every
other normal cap has width at least the prescribed padding. -/
theorem exists_phaseTransportWindow (M : ℕ+) (pad : ℕ) (phase a b : ℤ)
    (hSize : 2 * ((pad : ℤ) + (M : ℤ)) < b - a) :
    ∃ lo hi : ℤ, ∃ blocks : ℕ,
      a ≤ lo ∧ hi ≤ b ∧ 0 < blocks ∧ hi = lo + ((blocks * (M : ℕ) : ℕ) : ℤ) ∧
      lo ≡ phase [ZMOD (M : ℤ)] ∧ hi ≡ phase [ZMOD (M : ℤ)] ∧
      (if a ≡ phase [ZMOD (M : ℤ)] then lo = a else (pad : ℤ) ≤ lo - a) ∧
      (if b ≡ phase [ZMOD (M : ℤ)] then hi = b else (pad : ℤ) ≤ b - hi) ∧
      lo - a < (pad : ℤ) + (M : ℤ) ∧ b - hi < (pad : ℤ) + (M : ℤ) ∧
      ∀ start finish : ℤ,
        start ≡ phase [ZMOD (M : ℤ)] → finish ≡ phase [ZMOD (M : ℤ)] →
        (start = a ∨ (pad : ℤ) + (M : ℤ) ≤ start - a) →
        (finish = b ∨ (pad : ℤ) + (M : ℤ) ≤ b - finish) →
        lo ≤ start ∧ finish ≤ hi := by
  obtain ⟨high, low, hHigh, hLow, hHigh₁, hHigh₂, hLow₁, hLow₂⟩ :=
    exists_phasePadding_endpoints M M.pos phase b a pad
  have hM : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
  let lo := if a ≡ phase [ZMOD (M : ℤ)] then a else low
  let hi := if b ≡ phase [ZMOD (M : ℤ)] then b else high
  have hL : a ≤ lo ∧ lo - a < (pad : ℤ) + (M : ℤ) ∧ lo ≡ phase [ZMOD (M : ℤ)] := by
    by_cases h : a ≡ phase [ZMOD (M : ℤ)]
    · simp only [lo, if_pos h]
      exact ⟨le_rfl, by omega, h⟩
    · simp only [lo, if_neg h]
      exact ⟨by omega, by omega, hLow⟩
  have hU : hi ≤ b ∧ b - hi < (pad : ℤ) + (M : ℤ) ∧ hi ≡ phase [ZMOD (M : ℤ)] := by
    by_cases h : b ≡ phase [ZMOD (M : ℤ)]
    · simp only [hi, if_pos h]
      exact ⟨le_rfl, by omega, h⟩
    · simp only [hi, if_neg h]
      exact ⟨by omega, by omega, hHigh⟩
  have hPos : 0 < hi - lo := by
    have := hL.2.1
    have := hU.2.1
    omega
  have hDiv : (M : ℤ) ∣ hi - lo := Int.modEq_iff_dvd.mp (hL.2.2.trans hU.2.2.symm)
  let total := (hi - lo).toNat
  have hTotal : (total : ℤ) = hi - lo := Int.toNat_of_nonneg hPos.le
  have hDivN : (M : ℕ) ∣ total := Int.natCast_dvd_natCast.mp (hTotal.symm ▸ hDiv)
  obtain ⟨blocks, hBlocks⟩ := hDivN
  have hBpos : 0 < blocks := by
    by_contra! hzero
    have hBzero : blocks = 0 := Nat.eq_zero_of_le_zero hzero
    rw [hBzero, mul_zero] at hBlocks
    rw [hBlocks] at hTotal
    omega
  have hB : hi = lo + ((blocks * (M : ℕ) : ℕ) : ℤ) := by
    rw [hBlocks, Nat.mul_comm] at hTotal
    omega
  refine ⟨lo, hi, blocks, hL.1, hU.1, hBpos, hB, hL.2.2, hU.2.2, ?_, ?_, hL.2.1, hU.2.1, ?_⟩
  · by_cases h : a ≡ phase [ZMOD (M : ℤ)]
    · simp [lo, h]
    · simp only [lo, if_neg h]
      omega
  · by_cases h : b ≡ phase [ZMOD (M : ℤ)]
    · simp [hi, h]
    · simp only [hi, if_neg h]
      omega
  · intro start finish hStart hFinish hSL hSR
    constructor
    · rcases hSL with h | h
      · subst start
        simp [lo, hStart]
      · have := hL.2.1
        omega
    · rcases hSR with h | h
      · subst finish
        simp [hi, hFinish]
      · have := hU.2.1
        omega

end ContinuousRectangleTilings

