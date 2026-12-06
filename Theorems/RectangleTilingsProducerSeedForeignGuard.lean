import Theorems.RectangleTilingsProducerWindowGeometry

/-! A source seed straddles the actual outlet face. Positive clearance
of both its host and outgoing layer gives one exact seed clearance. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace ContinuousRectangleTilings

theorem producerWindowSeed_separated_of_host_and_farLayer
    {P : Finset (Box 3)} {M a K gap : ℕ} (D R : HalfOpenLatticeBox 3)
    (W : HalfOpenLatticeBox 2) (outputHeight : ℕ) (guard : ℤ)
    (X : ExteriorReceiver P M a K gap D)
    (hW : W.IsNestedIn (RodPrivateColumns.transverse D))
    (hDepth : ((a * M + gap : ℕ) : ℤ) ≤ D.upper 0 - D.lower 0)
    (hOutput : a * M + gap ≤ outputHeight) (hGuard : 0 < guard)
    (hR : R.lower 0 ≤ R.upper 0)
    (hHost : D.SeparatedBy R guard)
    (hFar : (D.farLayerBox 0 X.reflected outputHeight).SeparatedBy R guard) :
    (producerWindowSeed X W).SeparatedBy R guard := by
  have hLateral (j : Fin 3) (hj : j ≠ 0) :
      D.lower j ≤ (producerWindowSeed X W).lower j ∧
        (producerWindowSeed X W).upper j ≤ D.upper j := by
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
    exact ⟨(hW k).1, (hW k).2.2⟩
  obtain ⟨j, hHost⟩ := hHost
  by_cases hj : j = 0
  · subst j
    obtain ⟨k, hFar⟩ := hFar
    by_cases hk : k = 0
    · subst k
      refine ⟨0, ?_⟩
      have hOut : ((a * M + gap : ℕ) : ℤ) ≤ outputHeight := Int.ofNat_le.mpr hOutput
      have hDep : (0 : ℤ) ≤ ((a * M + gap : ℕ) : ℤ) := Int.natCast_nonneg _
      cases hRef : X.reflected <;>
        simp [HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab, producerWindowSeed,
          hRef, tailPrismBox, Nat.cast_add, Nat.cast_mul] at hFar ⊢ <;>
        rcases hHost with hHost | hHost <;> rcases hFar with hFar | hFar <;> omega
    · have hB := hLateral k hk
      simp only [HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab,
        Function.update_of_ne hk] at hFar
      refine ⟨k, ?_⟩
      rcases hFar with hFar | hFar
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  · have hB := hLateral j hj
    refine ⟨j, ?_⟩
    rcases hHost with hHost | hHost
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

end ContinuousRectangleTilings
