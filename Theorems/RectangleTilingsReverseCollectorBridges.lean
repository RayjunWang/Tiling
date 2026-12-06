import Theorems.RectangleTilingsCollectorBridgeChronology

/-! Read a stream arriving from the upper outside face on the same collector cut grid. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}

/-- A bridge from the upper outside movie is processed on the top face
of its assigned collector cell. Its stationary pieces are precisely in
the subsequent cells. -/
theorem reverseCollectorCell_readback (X : StraightMovieBridge M movie)
    (C : LiteralMovieChronology start finish M) (q : Fin C.count)
    (hCut : X.cut = (C.cell q.val).upper) (hArrival : finish ≤ X.arrival)
    (hFit : X.outgoing.width ≤ (C.cell q.val).width) (k : ℕ) (hk : k < C.count) :
    let I := C.cell k
    X.cells.filter (fun u => I.lower ≤ u movie ∧ u movie < I.upper) =
      if q.val < k then extrudedRegion movie I.lower I.width X.outgoing.footprint.finsetCells
      else if k = q.val then X.outgoing.movieCells else ∅ := by
  intro I
  have hW : I.lower + (I.width : ℤ) = I.upper := by have h := I.width_cast; omega
  have hOut : (C.cell q.val).lower ≤ X.outgoing.start := by
    have h := (C.cell q.val).width_cast
    have hCut' := hCut
    change X.outgoing.start + (X.outgoing.width : ℤ) = (C.cell q.val).upper at hCut'
    have hFit' : (X.outgoing.width : ℤ) ≤ ((C.cell q.val).width : ℤ) := Int.ofNat_le.mpr hFit
    omega
  rcases lt_trichotomy q.val k with hb | he | ha
  · rw [if_pos hb, ← hW]
    have hLo : X.cut ≤ I.lower := by
      rw [hCut, show I.lower = C.cut k from C.cell_lower hk, C.cell_upper q.isLt]
      exact C.cut_mono (by omega) hk.le
    exact X.through_readback I.lower I.width hLo (hW.symm ▸ (C.cell_bounds hk).2.trans hArrival)
  · have he' : k = q.val := he.symm
    subst k
    rw [if_neg (lt_irrefl _), if_pos rfl]
    change X.cells.filter (fun u =>
      (C.cell q.val).lower ≤ u movie ∧ u movie < (C.cell q.val).upper) = X.outgoing.movieCells
    rw [← hCut]
    exact X.departure_readback _ hOut
  · rw [if_neg (not_lt_of_ge ha.le), if_neg ha.ne]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hU, _, hHi⟩ := Finset.mem_filter.mp hu
    have hEarlier : I.upper ≤ (C.cell q.val).lower := by
      change (C.cell k).upper ≤ (C.cell q.val).lower
      rw [C.cell_upper hk, C.cell_lower q.isLt]
      exact C.cut_mono (by omega) q.isLt.le
    have hStart := ((X.movieCells_mem u).mp hU).1
    exact (not_le_of_gt hHi) (hEarlier.trans (hOut.trans hStart))

end ContinuousRectangleTilings.StraightMovieBridge
