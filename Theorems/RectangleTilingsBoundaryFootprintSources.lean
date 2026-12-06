import Theorems.RectangleTilingsBoundaryFullCapSources

/-! Exact cap-source readback from a verified constant physical obstacle footprint. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

theorem ExteriorFatChart.boundaryFullCaps_lower_eq_raw
    (ambient : HalfOpenLatticeBox 3) (lo hi : ℤ) (blocked : Finset (Site 3)) (hSpan : lo < hi)
    (oldHeight buffer wing capHeight : ℕ)
    (hTotal : ((oldHeight + buffer + capHeight : ℕ) : ℤ) = lo - ambient.lower 0)
    {fat : ℤ} (A : ExteriorFatChart fat ((ambient.axisSlab 0 lo hi).finsetCells \ blocked)) (hFat : 0 < fat)
    (hStable : ∀ u : Site 3, ambient.lower 0 ≤ u 0 → u 0 < lo →
      (u ∈ blocked ↔ Function.update u 0 lo ∈ blocked)) :
    boundaryFullCaps A (ambient.axisSlab 0 lo hi) 0 false oldHeight buffer wing capHeight =
      (ambient.axisSlab 0 (ambient.lower 0) lo).finsetCells \ blocked := by
  classical
  ext u
  rw [A.boundaryFullCaps_mem hFat (ambient.axisSlab 0 lo hi) Finset.sdiff_subset 0 false oldHeight buffer wing capHeight u]
  simp only [Bool.false_eq_true, if_false, boundaryFaceSite, HalfOpenLatticeBox.axisSlab,
    Function.update_self, Finset.mem_sdiff]
  have hStart : lo - ((oldHeight + buffer + capHeight : ℕ) : ℤ) = ambient.lower 0 := by omega
  rw [hStart]
  constructor
  · rintro ⟨hl, hh, hc, hn⟩
    have hc := ((ambient.axisSlab 0 lo hi).mem_finsetCells_iff _).mp hc
    have hTrans (j : Fin 3) (hj : j ≠ 0) : ambient.lower j ≤ u j ∧ u j < ambient.upper j := by
      simpa only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hc j
    refine ⟨(ambient.mem_axisSlab_finsetCells 0 (ambient.lower 0) lo u).mpr ⟨hl, hh, hTrans⟩, ?_⟩
    exact fun hw => hn ((hStable u hl hh).mp hw)
  · rintro ⟨hc, hn⟩
    obtain ⟨hl, hh, ht⟩ := (ambient.mem_axisSlab_finsetCells 0 (ambient.lower 0) lo u).mp hc
    refine ⟨hl, hh, ?_, ?_⟩
    · apply (ambient.mem_axisSlab_finsetCells 0 lo hi (Function.update u 0 lo)).mpr
      refine ⟨by simp, by simpa using hSpan, ?_⟩
      intro j hj
      simpa only [Function.update_of_ne hj] using ht j hj
    · exact fun hw => hn ((hStable u hl hh).mpr hw)

theorem ExteriorFatChart.boundaryFullCaps_upper_eq_raw
    (ambient : HalfOpenLatticeBox 3) (lo hi : ℤ) (blocked : Finset (Site 3)) (hSpan : lo < hi)
    (oldHeight buffer wing capHeight : ℕ)
    (hTotal : ((oldHeight + buffer + capHeight : ℕ) : ℤ) = ambient.upper 0 - hi)
    {fat : ℤ} (A : ExteriorFatChart fat ((ambient.axisSlab 0 lo hi).finsetCells \ blocked)) (hFat : 0 < fat)
    (hStable : ∀ u : Site 3, hi ≤ u 0 → u 0 < ambient.upper 0 →
      (u ∈ blocked ↔ Function.update u 0 (hi - 1) ∈ blocked)) :
    boundaryFullCaps A (ambient.axisSlab 0 lo hi) 0 true oldHeight buffer wing capHeight =
      (ambient.axisSlab 0 hi (ambient.upper 0)).finsetCells \ blocked := by
  classical
  ext u
  rw [A.boundaryFullCaps_mem hFat (ambient.axisSlab 0 lo hi) Finset.sdiff_subset 0 true oldHeight buffer wing capHeight u]
  simp only [if_true, boundaryFaceSite, HalfOpenLatticeBox.axisSlab, Function.update_self, Finset.mem_sdiff]
  have hEnd : hi + ((oldHeight + buffer + capHeight : ℕ) : ℤ) = ambient.upper 0 := by omega
  rw [hEnd]
  constructor
  · rintro ⟨hl, hh, hc, hn⟩
    have hc := ((ambient.axisSlab 0 lo hi).mem_finsetCells_iff _).mp hc
    have hTrans (j : Fin 3) (hj : j ≠ 0) : ambient.lower j ≤ u j ∧ u j < ambient.upper j := by
      simpa only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hc j
    refine ⟨(ambient.mem_axisSlab_finsetCells 0 hi (ambient.upper 0) u).mpr ⟨hl, hh, hTrans⟩, ?_⟩
    exact fun hw => hn ((hStable u hl hh).mp hw)
  · rintro ⟨hc, hn⟩
    obtain ⟨hl, hh, ht⟩ := (ambient.mem_axisSlab_finsetCells 0 hi (ambient.upper 0) u).mp hc
    refine ⟨hl, hh, ?_, ?_⟩
    · apply (ambient.mem_axisSlab_finsetCells 0 lo hi (Function.update u 0 (hi - 1))).mpr
      refine ⟨by simpa using (by omega : lo ≤ hi - 1), by simp, ?_⟩
      intro j hj
      simpa only [Function.update_of_ne hj] using ht j hj
    · exact fun hw => hn ((hStable u hl hh).mpr hw)

end ContinuousRectangleTilings
