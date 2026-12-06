import Theorems.RectangleTilingsStationaryArrayHold
import Theorems.RectangleTilingsSpatialArrayStages
import Theorems.RectangleTilingsCapInventoryPhases

/-! The cap arrays stay in their literal columns through the attached
ordinary birth. The positive birth tiling is reused with those columns now
owned by the two array boundaries. -/

set_option autoImplicit false
set_option maxHeartbeats 7500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

open scoped Classical

theorem carry_into_birth {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    {base : Finset (Site 3)} {reserve : Finset (Site 4)} {start : ℤ} {height : ℕ}
    {held born : ArrayBoundary P movie scale}
    (S : PositiveArrayStage base (ArrayBoundary.empty P movie scale) born
      (reserve ∪ extrudedRegion movie start height held.footprintSupport) start height)
    (hScale : 0 < scale) (hFit : held.Fits held.footprintSupport height)
    (hBorn : born.Fits born.footprintSupport height)
    (hApart : Disjoint held.footprintSupport born.footprintSupport)
    (hIn : held.footprintSupport ⊆ base)
    (hReserve : Disjoint reserve (extrudedRegion movie start height held.footprintSupport)) :
    let next := held.spatialUnion born hFit hBorn hApart
    PositiveArrayStage base held next reserve start height := by
  intro next
  let E := extrudedRegion movie start height held.footprintSupport
  have hWhole : held.below start ∪ held.above start height = E :=
    held.below_union_above_eq_full_support start height (fun p hp => (hFit p hp).1)
  have hBelow : held.below start ⊆ E := Finset.subset_union_left.trans hWhole.le
  have hNext : next.above start height = held.above start height ∪ born.above start height :=
    ArrayBoundary.spatialUnion_above hFit hBorn hApart hScale start
  have hOld : (ArrayBoundary.empty P movie scale).below start = ∅ := by
    simp [ArrayBoundary.empty, ArrayBoundary.below, arrayInputPrefix]
  have hDis : Disjoint (reserve ∪ E) (born.above start height) := by
    simpa only [hOld, Finset.empty_union] using S.reserveDisjoint
  have hEnd : born.footprintSupport ⊆ base := Finset.biUnion_subset.mpr fun p hp => (S.outputFits p hp).2
  have hOldDis : Disjoint (held.below start) (held.above start height) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨_, hxTime, hx⟩ := (mem_extrudedRegion _ _ _ _ _).mp hx
    obtain ⟨hyTime, _, hy⟩ := (mem_extrudedRegion _ _ _ _ _).mp hy
    by_cases he : p = q
    · subst q
      exact (not_lt_of_ge hyTime) hxTime
    · exact Finset.disjoint_left.mp (held.disjoint hp hq he) hx hy
  refine ⟨fun p hp => ⟨(hFit p hp).1, (hFit p hp).2.trans hIn⟩, ?_,
    Finset.subset_union_left.trans S.reserveSubset, ?_, ?_, ?_⟩
  · intro p hp
    have h := ArrayBoundary.spatialUnion_fits hFit hBorn hApart hScale p hp
    exact ⟨h.1, h.2.trans (Finset.union_subset hIn hEnd)⟩
  · rw [hNext, Finset.disjoint_union_right]
    exact ⟨hOldDis, hDis.mono_left (hBelow.trans Finset.subset_union_right)⟩
  · rw [hNext, ← Finset.union_assoc, hWhole, Finset.disjoint_union_right]
    exact ⟨hReserve, hDis.mono_left Finset.subset_union_left⟩
  · rw [hNext, ← Finset.union_assoc (held.below start), hWhole, ← Finset.union_assoc]
    simpa only [hOld, Finset.empty_union] using S.positive

theorem reflectBirth_withActualCap {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    {base : Finset (Site 3)} {reserve : Finset (Site 4)} {M : ℕ+}
    (V : EventInterval) (cap born : ArrayBoundary P movie scale) (hScale : 0 < scale)
    (hPeriod : (M : ℕ) ∣ V.width)
    (hCap : (cap.waitingDual M).Fits (cap.waitingDual M).footprintSupport V.width)
    (hBorn : born.Fits born.footprintSupport V.width)
    (hApart : Disjoint (cap.waitingDual M).footprintSupport born.footprintSupport)
    (hInside : (cap.waitingDual M).footprintSupport ⊆ base)
    (hClear : Disjoint (reflectRegion movie 0 reserve)
      (extrudedRegion movie (-V.upper) V.width (cap.waitingDual M).footprintSupport))
    (hStage : PositiveArrayStage base (ArrayBoundary.empty P movie scale) born
      (reflectRegion movie 0 reserve ∪ extrudedRegion movie (-V.upper) V.width (cap.waitingDual M).footprintSupport)
      (-V.upper) V.width) :
    let held := cap.waitingDual M
    let next := held.spatialUnion born hCap hBorn hApart
    let input := next.reflectHeight V.width
    let output := held.reflectHeight V.width
    PositiveArrayStage base input output reserve V.lower V.width ∧
      output.PhaseMatched M cap ∧ (input.waitingDual M).PhaseMatched M next := by
  intro held next input output
  have hBirth := hStage.carry_into_birth hScale hCap hBorn hApart hInside hClear
  have hOut : output.PhaseMatched M cap := by
    have hReflex : held.PhaseMatched M held := ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩
    exact ArrayBoundary.phaseMatched_trans (hReflex.reflect_periodic_to_waitingDual M hBirth.inputFits hPeriod)
      (cap.waitingDual_twice_phase M)
  have hIn : (input.waitingDual M).PhaseMatched M next := by
    have hReflex : next.PhaseMatched M next := ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩
    exact ArrayBoundary.phaseMatched_trans ((hReflex.reflect_periodic_to_waitingDual M hBirth.outputFits hPeriod).waitingDual M)
      (next.waitingDual_twice_phase M)
  have hTime : 0 - (-V.upper + (V.width : ℤ)) = V.lower := by have h := V.width_cast; omega
  refine ⟨?_, hOut, hIn⟩
  simpa only [hTime, reflectRegion_involutive] using hBirth.reflect 0

end ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage
