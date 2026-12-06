import Theorems.RectangleTilingsCoarseLeadNetworkChart
import Theorems.RectangleTilingsClippedTerminalFatness
import Theorems.RectangleTilingsStationaryEnclosureAnnuli

/-! Actual stationary enclosure endpoints on the ambient-relative coarse mesh. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

theorem regularIntervalCut_isCoarseAtlasCut (B : HalfOpenLatticeBox 3)
    (C fat : ℕ) (hC : 0 < C) (hFat : fat ≤ C) (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (j : Fin 3) (k : ℕ) (hk : k ≤ regularBoxWidth B j / C) :
    IsCoarseAtlasCut B B.lower C fat j (regularIntervalCut (B.lower j) (regularBoxWidth B j) C k) := by
  let N := regularBoxWidth B j
  let f := regularIntervalCut (B.lower j) N C
  have hStart : f 0 = B.lower j := regularIntervalCut_start _ _ _ hC (regularBoxWidth_ge B C hB j)
  have hEnd : f (N / C) = B.upper j := by
    simp only [f, regularIntervalCut_end, N, regularBoxWidth_cast B C hB j]
    omega
  change IsCoarseAtlasCut B B.lower C fat j (f k)
  by_cases hk0 : k = 0
  · exact Or.inl (hk0 ▸ hStart)
  by_cases hk1 : k = N / C
  · exact Or.inr (Or.inl (hk1 ▸ hEnd))
  have hlt : k < N / C := lt_of_le_of_ne hk hk1
  have hlo := regularIntervalCut_gap (B.lower j) N C 0 k hC (Nat.zero_le _) hk (Nat.pos_of_ne_zero hk0)
  have hhi := regularIntervalCut_gap (B.lower j) N C k (N / C) hC hk le_rfl hlt
  change _ ≤ f k - f 0 at hlo
  change _ ≤ f (N / C) - f k at hhi
  rw [hStart] at hlo
  rw [hEnd] at hhi
  have hd : (fat : ℤ) ≤ C := Int.ofNat_le.mpr hFat
  refine Or.inr (Or.inr ⟨?_, by omega, by omega⟩)
  change regularIntervalCut (B.lower j) N C k ≡ B.lower j [ZMOD (C : ℤ)]
  rw [regularIntervalCut, if_pos hlt]
  apply Int.modEq_iff_dvd.mpr
  have hMul : (C : ℤ) ∣ ((k * C : ℕ) : ℤ) := by exact_mod_cast Nat.dvd_mul_left C k
  simpa only [sub_add_cancel_left, neg_add_cancel_left] using hMul.neg_right

/-- Enclosures from the ambient regular-grid constructor fit the
same coarse atlas as the physical rooms and leads. -/
theorem HasRegularEndpoints.isCoarseAtlasCut {C : ℕ} {B R : HalfOpenLatticeBox 3}
    (h : HasRegularEndpoints B C R) (fat : ℕ) (hC : 0 < C) (hFat : fat ≤ C)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j) (j : Fin 3) :
    IsCoarseAtlasCut B B.lower C fat j (R.lower j) ∧ IsCoarseAtlasCut B B.lower C fat j (R.upper j) := by
  obtain ⟨lo, hlo, hi, hhi, hL, hU⟩ := h j
  exact ⟨hL ▸ regularIntervalCut_isCoarseAtlasCut B C fat hC hFat hB j lo hlo,
    hU ▸ regularIntervalCut_isCoarseAtlasCut B C fat hC hFat hB j hi hhi⟩

/-- One regular-period width makes the enclosure neutral even when
its other coordinates are clipped by unaligned ambient upper walls. -/
theorem HasRegularEndpoints.projected_charge_zero {C : ℕ} {B R : HalfOpenLatticeBox 3}
    (h : HasRegularEndpoints B C R) (hC : 0 < C)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j) (hPos : ∀ j, R.lower j < R.upper j)
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) (M : ℕ)
    (hM : ∀ t ∈ Q, ∀ j, (t j : ℕ) ∣ M) (hMC : M ∣ C)
    (j : Fin 3) (hInterior : R.upper j ≠ B.upper j ∨ (M : ℤ) ∣ B.upper j - B.lower j) :
    finiteRegionCharge Q R.finsetCells = 0 := by
  apply hQ.latticeBoxCharge_zero_of_one_multiple_side_three M hM R (fun k => (hPos k).le) j
  obtain ⟨hl, hu⟩ := h.endpoint_phases hC hB hPos j
  have hDiv : (M : ℤ) ∣ (C : ℤ) := Int.natCast_dvd_natCast.mpr hMC
  have hLower : (M : ℤ) ∣ R.lower j - B.lower j := hDiv.trans (Int.modEq_iff_dvd.mp hl.symm)
  have hUpper : (M : ℤ) ∣ R.upper j - B.lower j := by
    rcases hu with he | he
    · rw [he]
      exact hInterior.resolve_left (not_not_intro he)
    · exact hDiv.trans (Int.modEq_iff_dvd.mp he.symm)
  have hSub := dvd_sub hUpper hLower
  rwa [sub_sub_sub_cancel_right] at hSub

end ContinuousRectangleTilings
