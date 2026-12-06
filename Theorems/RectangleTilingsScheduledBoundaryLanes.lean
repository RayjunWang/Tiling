import Theorems.RectangleTilingsActualBoundaryRecoderLanes

/-! The two sets of real recoder lanes meet the exact internal slots and
have no spurious reserve in the opposite end pad. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000

namespace ContinuousRectangleTilings.BoundaryRetainingLane

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {W : EventInterval}
  {pad terminalMin slotWidth : ℕ}
  (D : BoundaryRecoderChronology M W pad (terminalMin + (M : ℕ)) slotWidth)

theorem scheduled_forward (C : PeriodicMovieClip M movie)
    (L : BoundaryRetainingLane P C W true (D.targetOffset true C.phaseGroup) terminalMin) :
    let t := (collectorPhaseIndex M L.bridge.incoming.phaseGroup).val
    let k := D.core.cell t
    L.bridge.cut = W.lower ∧ L.bridge.arrival = k.lower ∧ L.bridge.arrivalWidth ≤ k.width ∧
      W.lower + (pad : ℤ) ≤ L.bridge.arrival ∧
      L.bridge.arrival + (L.bridge.arrivalWidth : ℤ) ≤ W.upper - (D.rear : ℤ) := by
  intro t k
  have hPhase : L.bridge.incoming.phaseGroup = C.phaseGroup := L.terminal_normalSupport.2.2.2.2.2
  have ht : t < D.core.count := D.count.symm ▸ (collectorPhaseIndex M L.bridge.incoming.phaseGroup).isLt
  have hArrival : L.bridge.arrival = k.lower := by
    change L.bridge.arrival = (D.core.cell (collectorPhaseIndex M L.bridge.incoming.phaseGroup).val).lower
    rw [hPhase, (D.targetOffset_spec true C.phaseGroup).2.2.2]
    exact L.cut_exact.2
  have hWidth : L.bridge.arrivalWidth ≤ k.width := by
    change L.bridge.arrivalWidth ≤ (D.core.cell (collectorPhaseIndex M L.bridge.incoming.phaseGroup).val).width
    rw [(D.slots L.bridge.incoming.phaseGroup).2.2]
    have he := congrArg PeriodicMovieClip.width L.terminal_exact
    change L.bridge.arrivalWidth = L.terminalWidth at he
    exact he.le.trans (L.terminal_bounds.2.le.trans D.terminal_fits_slot)
  refine ⟨L.virtual_boundaryFace, hArrival, hWidth, ?_, ?_⟩
  · rw [hArrival]
    exact (D.core.cell_bounds ht).1
  · rw [hArrival]
    have hm := Int.ofNat_le.mpr hWidth
    have hw := k.width_cast
    have hu : k.upper ≤ W.upper - (D.rear : ℤ) := (D.core.cell_bounds ht).2
    omega

theorem scheduled_backward (C : PeriodicMovieClip M movie)
    (R : BoundaryRetainingLane P C W false (D.targetOffset false C.phaseGroup) terminalMin) :
    let t := (collectorPhaseIndex M R.bridge.outgoing.phaseGroup).val
    let k := D.core.cell t
    R.bridge.arrival = W.upper ∧ R.bridge.cut = k.upper ∧ R.bridge.outgoing.width ≤ k.width ∧
      W.lower + (pad : ℤ) ≤ R.bridge.outgoing.start ∧ R.bridge.cut ≤ W.upper - (D.rear : ℤ) := by
  intro t k
  have hPhase : R.bridge.outgoing.phaseGroup = C.phaseGroup := R.terminal_normalSupport.2.2.2.2.2
  have ht : t < D.core.count := D.count.symm ▸ (collectorPhaseIndex M R.bridge.outgoing.phaseGroup).isLt
  have hCut : R.bridge.cut = k.upper := by
    change R.bridge.cut = (D.core.cell (collectorPhaseIndex M R.bridge.outgoing.phaseGroup).val).upper
    rw [hPhase, (D.targetOffset_spec false C.phaseGroup).2.2.2]
    exact R.cut_exact.1
  have hWidth : R.bridge.outgoing.width ≤ k.width := by
    change R.bridge.outgoing.width ≤ (D.core.cell (collectorPhaseIndex M R.bridge.outgoing.phaseGroup).val).width
    rw [(D.slots R.bridge.outgoing.phaseGroup).2.2]
    have he := congrArg PeriodicMovieClip.width R.terminal_exact
    change R.bridge.outgoing.width = R.terminalWidth at he
    exact he.le.trans (R.terminal_bounds.2.le.trans D.terminal_fits_slot)
  refine ⟨R.virtual_boundaryFace, hCut, hWidth, ?_, ?_⟩
  · have hm := Int.ofNat_le.mpr hWidth
    have hw := k.width_cast
    have hl : W.lower + (pad : ℤ) ≤ k.lower := (D.core.cell_bounds ht).1
    change R.bridge.outgoing.start + (R.bridge.outgoing.width : ℤ) = k.upper at hCut
    omega
  · rw [hCut]
    exact (D.core.cell_bounds ht).2

end ContinuousRectangleTilings.BoundaryRetainingLane

