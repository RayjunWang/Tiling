import Theorems.RectangleTilingsRecodingStreamBalance

/-! Place the complementary clips at the actual two faces of a periodic slab. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_complementary_stream_thickness (M : ℕ+) (before minimum : ℕ) :
    ∃ after : ℕ, minimum ≤ after ∧ after < minimum + (M : ℕ) ∧ (M : ℕ) ∣ before + after := by
  let total := roundUpMultiple (M : ℕ) ((before : ℤ) + (minimum : ℤ))
  obtain ⟨hd, hlo, hhi⟩ := roundUpMultiple_spec M.pos ((before : ℤ) + (minimum : ℤ))
  change (M : ℤ) ∣ total at hd
  change (before : ℤ) + (minimum : ℤ) ≤ total at hlo
  change total < (before : ℤ) + (minimum : ℤ) + (M : ℤ) at hhi
  let after := (total - (before : ℤ)).toNat
  have hAfter : (after : ℤ) = total - (before : ℤ) := Int.toNat_of_nonneg (by omega)
  refine ⟨after, ?_, ?_, ?_⟩
  · exact Int.ofNat_le.mp (by omega)
  · exact Int.ofNat_lt.mp (by push_cast; omega)
  · apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_add, hAfter, add_sub_cancel]
    exact hd

/-- Once the incoming clip and its absolute phase are fixed, choose a
complementary thickness using only the period and a fixed minimum width.
Every translated outgoing clip reaches the literal top of the slab. -/
theorem exists_literalRecodingStreamPair (M : ℕ+) (F : HalfOpenLatticeBox 3) (time : Fin 3)
    (start : ℤ) (before minimum : ℕ)
    (hOrder : ∀ j, F.lower j ≤ F.upper j)
    (hStart : F.lower time = start) (hCut : F.upper time = start + (before : ℤ)) :
    ∃ after : ℕ, minimum ≤ after ∧ after < minimum + (M : ℕ) ∧ (M : ℕ) ∣ before + after ∧
    ∀ H : ℕ, before + after ≤ H → (M : ℕ) ∣ H →
    ∀ delta : Site 3, (∀ j, (M : ℤ) ∣ delta j) →
      let cut := start + (before : ℤ)
      let B := F.axisSlab time start (cut + (after : ℤ))
      let shift := Function.update delta time ((H : ℤ) - ((before + after : ℕ) : ℤ))
      let outgoing := (clipBoxAtFace B time cut true).translate shift
      (∀ j, B.lower j ≤ B.upper j) ∧
      (B.lower time ≤ cut ∧ cut ≤ B.upper time) ∧
      (M : ℤ) ∣ B.upper time - B.lower time ∧
      (∀ j, (M : ℤ) ∣ shift j) ∧
      clipBoxAtFace B time cut false = F ∧
      outgoing.lower time = start + (H : ℤ) - (after : ℤ) ∧
      outgoing.upper time = start + (H : ℤ) ∧
      (∀ j ≠ time, outgoing.lower j = delta j + F.lower j ∧ outgoing.upper j = delta j + F.upper j) := by
  obtain ⟨after, hMin, hMax, hPhase⟩ := exists_complementary_stream_thickness M before minimum
  refine ⟨after, hMin, hMax, hPhase, ?_⟩
  intro H hFit hPeriod delta hDelta cut B shift outgoing
  have h₁ : B.lower time = start := by simp [B, HalfOpenLatticeBox.axisSlab]
  have h₂ : B.upper time = cut + (after : ℤ) := by simp [B, HalfOpenLatticeBox.axisSlab]
  have h₃ : (M : ℤ) ∣ B.upper time - B.lower time := by
    have h := Int.natCast_dvd_natCast.mpr hPhase
    rw [h₁, h₂]
    change (M : ℤ) ∣ (start + (before : ℤ) + (after : ℤ)) - start
    simpa only [Nat.cast_add, add_assoc, add_sub_cancel_left] using h
  have hTime : (M : ℤ) ∣ (H : ℤ) - ((before + after : ℕ) : ℤ) :=
    dvd_sub (Int.natCast_dvd_natCast.mpr hPeriod) (Int.natCast_dvd_natCast.mpr hPhase)
  refine ⟨?_, ?_, h₃, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases h : j = time
    · subst j
      rw [h₁, h₂]
      dsimp only [cut]
      omega
    · simpa [B, HalfOpenLatticeBox.axisSlab, Function.update_of_ne h] using hOrder j
  · rw [h₁, h₂]
    dsimp only [cut]
    constructor <;> omega
  · intro j
    by_cases h : j = time
    · subst j
      simpa [shift] using hTime
    · simpa [shift, Function.update_of_ne h] using hDelta j
  · apply HalfOpenLatticeBox.ext <;> funext j
    all_goals
      by_cases h : j = time
      · subst j
        simp [B, cut, clipBoxAtFace, HalfOpenLatticeBox.axisSlab, hStart, hCut]
      · simp [B, clipBoxAtFace, HalfOpenLatticeBox.axisSlab, Function.update_of_ne h]
  · simp [outgoing, shift, cut, clipBoxAtFace, HalfOpenLatticeBox.translate, Nat.cast_add]
    all_goals ring
  · simp [outgoing, shift, B, cut, clipBoxAtFace, HalfOpenLatticeBox.axisSlab,
      HalfOpenLatticeBox.translate, Nat.cast_add]
    all_goals ring
  · intro j hj
    simp [outgoing, shift, B, clipBoxAtFace, HalfOpenLatticeBox.axisSlab,
      HalfOpenLatticeBox.translate, Function.update_of_ne hj]

end ContinuousRectangleTilings

