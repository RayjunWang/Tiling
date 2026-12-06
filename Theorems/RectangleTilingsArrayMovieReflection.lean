import Theorems.RectangleTilingsLiteralArrayStages
import Theorems.RectangleTilingsReflectedOuterCap
import Theorems.RectangleTilingsBoundaryReflection

/-! Reflecting a full movie stage retains the exact array carrier keys. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ProjectedArray

namespace ArrayBoundary

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

/-- Reflection changes only the local movie height of an atom. -/
def reflectHeight (A : ArrayBoundary P movie scale) (H : ℕ) : ArrayBoundary P movie scale :=
  { A with height := fun p => H - A.height p }

theorem reflectHeight_fits {A : ArrayBoundary P movie scale} {H : ℕ} {base : Finset (Site 3)}
    (hA : A.Fits base H) : (A.reflectHeight H).Fits base H :=
  fun p hp => ⟨Nat.sub_le _ _, (hA p hp).2⟩

theorem reflectHeight_below (A : ArrayBoundary P movie scale) {base : Finset (Site 3)}
    (c start : ℤ) (H : ℕ) (hA : A.Fits base H) :
    (A.reflectHeight H).below (c - (start + (H : ℤ))) = reflectRegion movie c (A.above start H) := by
  unfold below above arrayInputPrefix arrayOutputTail
  rw [reflectRegion_biUnion]
  apply Finset.biUnion_congr rfl
  intro p hp
  have h := (hA p hp).1
  rw [reflectRegion_movie_extruded]
  change extrudedRegion movie (c - (start + (H : ℤ))) (H - A.height p)
      (arrayFootprint movie (A.atom p) scale).finsetCells =
    extrudedRegion movie (c - (start + (A.height p : ℤ) + ((H - A.height p : ℕ) : ℤ)))
      (H - A.height p) (arrayFootprint movie (A.atom p) scale).finsetCells
  rw [Nat.cast_sub h]
  congr 1
  ring

theorem reflectHeight_above (A : ArrayBoundary P movie scale) {base : Finset (Site 3)}
    (c start : ℤ) (H : ℕ) (hA : A.Fits base H) :
    (A.reflectHeight H).above (c - (start + (H : ℤ))) H = reflectRegion movie c (A.below start) := by
  unfold above below arrayInputPrefix arrayOutputTail
  rw [reflectRegion_biUnion]
  apply Finset.biUnion_congr rfl
  intro p hp
  have h := (hA p hp).1
  rw [reflectRegion_movie_extruded]
  change extrudedRegion movie (c - (start + (H : ℤ)) + ((H - A.height p : ℕ) : ℤ)) (H - (H - A.height p))
      (arrayFootprint movie (A.atom p) scale).finsetCells =
    extrudedRegion movie (c - (start + (A.height p : ℤ))) (A.height p)
      (arrayFootprint movie (A.atom p) scale).finsetCells
  rw [Nat.sub_sub_self h, Nat.cast_sub h]
  congr 1
  ring

theorem PhaseMatched.reflectHeight {A B : ArrayBoundary P movie scale} {M H K : ℕ}
    {base : Finset (Site 3)} (h : A.PhaseMatched M B) (hA : A.Fits base H) (hB : B.Fits base K)
    (hLength : Nat.ModEq M H K) : (A.reflectHeight H).PhaseMatched M (B.reflectHeight K) := by
  refine ⟨h.1, fun p hp => ?_⟩
  exact hLength.sub (hA p hp).1 (hB p (h.1 ▸ hp)).1 (h.2 p hp)

end ArrayBoundary

namespace PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}
  {A B : ArrayBoundary P movie scale} {reserve : Finset (Site 4)} {start : ℤ} {H : ℕ}

/-- Both boundary roles and the literal reserve are reflected. -/
theorem reflect (S : PositiveArrayStage base A B reserve start H) (c : ℤ) :
    PositiveArrayStage base (B.reflectHeight H) (A.reflectHeight H) (reflectRegion movie c reserve)
      (c - (start + (H : ℤ))) H := by
  have hIn := B.reflectHeight_below c start H S.outputFits
  have hOut := A.reflectHeight_above c start H S.inputFits
  refine ⟨ArrayBoundary.reflectHeight_fits S.outputFits, ArrayBoundary.reflectHeight_fits S.inputFits, ?_, ?_, ?_, ?_⟩
  · rw [← reflectRegion_movie_extruded]
    exact reflectRegion_subset movie c S.reserveSubset
  · rw [hIn, hOut]
    exact reflectRegion_disjoint movie c S.boundaryDisjoint.symm
  · rw [hIn, hOut, ← reflectRegion_union, Finset.union_comm]
    exact reflectRegion_disjoint movie c S.reserveDisjoint
  · rw [hIn, hOut, ← reflectRegion_union, ← reflectRegion_movie_extruded, ← reflectRegion_union]
    rw [← reflectRegion_sdiff]
    simpa only [Finset.union_comm (B.above start H) (A.below start)] using S.positive.reflect movie c

end PositiveArrayStage

end ContinuousRectangleTilings.ProjectedArray
