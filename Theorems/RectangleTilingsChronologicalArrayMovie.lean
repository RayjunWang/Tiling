import Theorems.RectangleTilingsLiteralArrayStages

/-! Compose a finite chronological movie with literal array boundaries. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}

namespace ArrayBoundary

theorem shiftHeight_zero (A : ArrayBoundary P movie scale) : A.shiftHeight 0 = A := by
  cases A
  simp [shiftHeight]

theorem PhaseMatched.shiftHeight_left {M H : ℕ} {A B : ArrayBoundary P movie scale}
    (h : PhaseMatched M A B) (hH : M ∣ H) : PhaseMatched M (A.shiftHeight H) B := by
  refine ⟨h.1, fun p hp => ?_⟩
  have h0 : Nat.ModEq M H 0 := (Nat.modEq_zero_iff_dvd).mpr hH
  simpa only [ArrayBoundary.shiftHeight, zero_add] using h0.add (h.2 p hp)

end ArrayBoundary

namespace PositiveArrayStage

/-- Each internal join is filled by the literal original arrays. The
external boundary and each stage's actual reserve are retained. -/
theorem concat_periodic (M : ℕ) (hM : ∀ R ∈ P, (R movie : ℕ) ∣ M)
    (cuts : ℕ → ℤ) (height : ℕ → ℕ)
    (input output : ℕ → ArrayBoundary P movie scale) (keep : ℕ → Finset (Site 4))
    (n : ℕ)
    (hStage : ∀ k ≤ n, PositiveArrayStage base (input k) (output k) (keep k) (cuts k) (height k))
    (hPeriod : ∀ k ≤ n, M ∣ height k)
    (hCuts : ∀ k < n, cuts (k + 1) = cuts k + (height k : ℤ))
    (hPhase : ∀ k < n, ArrayBoundary.PhaseMatched M (output k) (input (k + 1))) :
    let elapsed := (Finset.range n).sum height
    let total := (Finset.range (n + 1)).sum height
    let reserved := (Finset.range (n + 1)).biUnion keep
    cuts n = cuts 0 + (elapsed : ℤ) ∧
      PositiveArrayStage base (input 0) ((output n).shiftHeight elapsed) reserved (cuts 0) total := by
  classical
  induction n with
  | zero =>
    simpa [ArrayBoundary.shiftHeight_zero] using And.intro (rfl : cuts 0 = cuts 0) (hStage 0 le_rfl)
  | succ n ih =>
    obtain ⟨hc, hInitial⟩ := ih (fun k hk => hStage k (hk.trans (Nat.le_succ _)))
      (fun k hk => hPeriod k (hk.trans (Nat.le_succ _)))
      (fun k hk => hCuts k (hk.trans (Nat.lt_succ_self _)))
      (fun k hk => hPhase k (hk.trans (Nat.lt_succ_self _)))
    let H := (Finset.range (n + 1)).sum height
    have hEnd : cuts (n + 1) = cuts 0 + (H : ℤ) := by
      change cuts n = cuts 0 + (((Finset.range n).sum height : ℕ) : ℤ) at hc
      rw [hCuts n (Nat.lt_succ_self n), hc]
      simp only [H, Finset.sum_range_succ, Nat.cast_add, add_assoc]
    have hH : M ∣ H := by
      apply Finset.dvd_sum
      intro k hk
      exact hPeriod k ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans (Nat.le_succ n))
    have hPrev : M ∣ (Finset.range n).sum height := by
      apply Finset.dvd_sum
      intro k hk
      exact hPeriod k ((Nat.le_of_lt (Finset.mem_range.mp hk)).trans (Nat.le_succ n))
    have hNext := hStage (n + 1) le_rfl
    rw [hEnd] at hNext
    have hJoined := hInitial.append hNext hM hH ((hPhase n (Nat.lt_succ_self n)).shiftHeight_left hPrev)
    refine ⟨hEnd, ?_⟩
    have hKeep : (Finset.range (n + 1 + 1)).biUnion keep =
        (Finset.range (n + 1)).biUnion keep ∪ keep (n + 1) := by
      rw [Finset.range_add_one, Finset.biUnion_insert]
      exact Finset.union_comm _ _
    simpa only [hKeep, Finset.sum_range_succ, H] using hJoined

/-- Restore a disjoint positive temporary reserve while retaining the
arrays and all permanent reserved cells in place. -/
theorem restoreReserve {A B : ArrayBoundary P movie scale} {start : ℤ} {height : ℕ}
    {permanent temporary : Finset (Site 4)}
    (h : PositiveArrayStage base A B (permanent ∪ temporary) start height)
    (hDis : Disjoint permanent temporary) (hTile : FiniteRegionTiling P temporary) :
    PositiveArrayStage base A B permanent start height := by
  let occupied := A.below start ∪ B.above start height
  let full := extrudedRegion movie start height base
  have hOldD : Disjoint (permanent ∪ temporary) occupied := h.reserveDisjoint
  have hSub : temporary ⊆ full \ (permanent ∪ occupied) := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨h.reserveSubset (Finset.mem_union_right _ hu), ?_⟩
    intro hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.disjoint_left.mp hDis hx hu
    · exact Finset.disjoint_left.mp hOldD (Finset.mem_union_right _ hu) hx
  have hEq : (full \ (permanent ∪ occupied)) \ temporary = full \ ((permanent ∪ temporary) ∪ occupied) := by
    have hh : (full \ (permanent ∪ occupied)) \ temporary = full \ ((permanent ∪ occupied) ∪ temporary) :=
      sdiff_sdiff _ _ _
    rw [hh]
    simp only [Finset.union_comm, Finset.union_assoc, Finset.union_left_comm]
  have hFill : FiniteRegionTiling P (full \ (permanent ∪ occupied)) := by
    rw [← Finset.sdiff_union_of_subset hSub]
    refine FiniteRegionTiling.union ?_ hTile Finset.sdiff_disjoint
    rw [hEq]
    exact h.positive
  exact ⟨h.inputFits, h.outputFits, Finset.subset_union_left.trans h.reserveSubset,
    h.boundaryDisjoint, (Finset.disjoint_union_left.mp hOldD).1, hFill⟩

end PositiveArrayStage
end ContinuousRectangleTilings.ProjectedArray
