import Theorems.RectangleTilingsPrefixArrayHistory
import Theorems.RectangleTilingsPeriodicScheduledWaitingStage

/-! Actual birth and wait stages join to the coherent prefix history
by individual carrier phases, preserving all original birth heights. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

namespace ArrayBoundary

variable {P : Finset (Box 4)} {movie : Fin 4} {scale M : ℕ}

theorem phaseMatched_symm {A B : ArrayBoundary P movie scale} (h : A.PhaseMatched M B) :
    B.PhaseMatched M A := by
  refine ⟨h.1.symm, fun p hp => ?_⟩
  exact (h.2 p (h.1.symm ▸ hp)).symm

theorem phaseMatched_trans {A B C : ArrayBoundary P movie scale}
    (h : A.PhaseMatched M B) (g : B.PhaseMatched M C) : A.PhaseMatched M C :=
  ⟨h.1.trans g.1, fun p hp => (h.2 p hp).trans (g.2 p (h.1 ▸ hp))⟩

end ArrayBoundary

namespace PrefixArrayHistory

variable {P : Finset (Box 4)} {movie : Fin 4} {scale n : ℕ}
variable {initial : ArrayBoundary P movie scale} {born : Fin n → ArrayBoundary P movie scale}

theorem carrier_count_bound (H : PrefixArrayHistory initial born) (k : ℕ) :
    (H.state k).carriers.card ≤ initial.carriers.card +
      ∑ e ∈ arrayBirthPrefix n k, (born e).carriers.card := by
  rw [H.carriers]
  exact Finset.card_union_le _ _ |>.trans (Nat.add_le_add_left Finset.card_biUnion_le _)

/-- The concrete event stage is inserted beside the stored old prefix.
Its actual relative heights need only match the next prefix modulo M. -/
theorem keep_during_birth (H : PrefixArrayHistory initial born)
    (M : ℕ+) (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    {k : ℕ} (hk : k < n) (base : Finset (Site 3)) (start : ℤ) (height : ℕ)
    (keep : Finset (Site 4)) (hScale : 0 < scale)
    (hPeriod : (M : ℕ) ∣ height) (hHeight : (M : ℕ) ≤ height)
    (hInside : (H.state k).footprintSupport ⊆ base)
    (hBorn : (born ⟨k, hk⟩).Fits (base \ (H.state k).footprintSupport) height)
    (hKeep : Disjoint keep (extrudedRegion movie start height (H.state k).footprintSupport))
    (stage : PositiveArrayStage base (ArrayBoundary.empty P movie scale) (born ⟨k, hk⟩)
      (keep ∪ extrudedRegion movie start height (H.state k).footprintSupport) start height) :
    ∃ L R : ArrayBoundary P movie scale,
      L.PhaseMatched (M : ℕ) (H.state k) ∧
      R.PhaseMatched (M : ℕ) (H.state (k + 1)) ∧
      PositiveArrayStage base L R keep start height := by
  obtain ⟨L, R, hL, hR, hOld, hNew, hStage⟩ :=
    PositiveArrayStage.keepStationaryArraysDuringBirth M hM (H.state k) (born ⟨k, hk⟩)
      base start height keep hScale hPeriod hHeight hInside hBorn hKeep stage
  exact ⟨L, R, hL, H.birth_output_phase M hk R hR hOld hNew, hStage⟩

/-- Every positive periodic wait admits the actual prefix's individual
modulo heights, while keeping its exact carrier set and footprints. -/
theorem periodic_representative (H : PrefixArrayHistory initial born)
    (M : ℕ+) (k height : ℕ) (hHeight : 0 < height) (hPeriod : (M : ℕ) ∣ height) :
    let S := (H.state k).periodicRepresentative M
    S.PhaseMatched (M : ℕ) (H.state k) ∧
      S.carriers = (H.state k).carriers ∧
      S.footprintSupport = (H.state k).footprintSupport ∧
      ∀ p ∈ S.carriers, S.height p ≤ height := by
  intro S
  refine ⟨ArrayBoundary.phaseMatched_symm ((H.state k).periodicRepresentative_phase M), rfl, rfl, ?_⟩
  intro p _
  exact (Nat.mod_lt _ M.pos).le.trans (Nat.le_of_dvd hHeight hPeriod)

end PrefixArrayHistory
end ContinuousRectangleTilings.ProjectedArray
