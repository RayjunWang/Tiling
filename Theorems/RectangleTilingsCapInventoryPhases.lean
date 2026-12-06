import Theorems.RectangleTilingsRealizedParkedWaitingCell
import Theorems.RectangleTilingsRightEdgeStageSources

/-! Exact residue synchronization for actual cap inventories.  Original
heights may be arbitrarily large and remain individual.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.ArrayBoundary
variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem PhaseMatched.waitingDual {A B : ArrayBoundary P movie scale} (M : ℕ+)
    (h : A.PhaseMatched M B) : (A.waitingDual M).PhaseMatched M (B.waitingDual M) := by
  refine ⟨h.1, fun p hp => ?_⟩
  have he : A.height p % (M : ℕ) = B.height p % (M : ℕ) := h.2 p hp
  change Nat.ModEq (M : ℕ) ((M : ℕ) - A.height p % (M : ℕ)) ((M : ℕ) - B.height p % (M : ℕ))
  rw [he]

theorem waitingDual_twice_phase (A : ArrayBoundary P movie scale) (M : ℕ+) :
    ((A.waitingDual M).waitingDual M).PhaseMatched M A := by
  refine ⟨rfl, fun p hp => ?_⟩
  change Nat.ModEq (M : ℕ) ((M : ℕ) - ((M : ℕ) - A.height p % (M : ℕ)) % (M : ℕ)) (A.height p)
  by_cases hz : A.height p % (M : ℕ) = 0
  · simp only [hz, Nat.sub_zero, Nat.mod_self]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (M : ℕ))).trans
      (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hz)).symm
  have hm : (M : ℕ) - A.height p % (M : ℕ) < (M : ℕ) := Nat.sub_lt M.pos (Nat.pos_of_ne_zero hz)
  rw [Nat.mod_eq_of_lt hm, Nat.sub_sub_self (Nat.mod_lt _ M.pos).le]
  exact (A.periodicRepresentative_phase M).2 p hp |>.symm

theorem PhaseMatched.reflect_periodic_to_waitingDual
    {A B : ArrayBoundary P movie scale} {base : Finset (Site 3)} {height : ℕ}
    (M : ℕ+) (h : A.PhaseMatched M B) (hA : A.Fits base height) (hPeriod : (M : ℕ) ∣ height) :
    (A.reflectHeight height).PhaseMatched M (B.waitingDual M) := by
  have hInside : B.footprintSupport ⊆ base := by
    rw [← h.footprintSupport_eq]
    intro x hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    exact (hA p hp).2 hx
  have hRep : (B.periodicRepresentative M).Fits base (M : ℕ) := by
    intro p hp
    refine ⟨(Nat.mod_lt _ M.pos).le, ?_⟩
    exact (Finset.subset_biUnion_of_mem
      (fun q => (arrayFootprint movie (B.atom q) scale).finsetCells) hp).trans hInside
  exact (phaseMatched_trans h (B.periodicRepresentative_phase M)).reflectHeight hA hRep
    ((Nat.modEq_zero_iff_dvd.mpr hPeriod).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm)

end ContinuousRectangleTilings.ProjectedArray.ArrayBoundary
