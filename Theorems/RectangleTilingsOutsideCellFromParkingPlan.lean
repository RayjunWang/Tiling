import Theorems.RectangleTilingsCausalOutsideCellReadback
import Theorems.RectangleTilingsOrientedUnaryParkingPlan
import Theorems.RectangleTilingsOnlineParkedRightEdge

/-! The original and parked bridges in a local plan enter the outside
chronology with their literal lengths, endpoints and reserved cells. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

open FixedRunParking

variable {κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  {T : LiteralMoviePorts M movie face upper countBound forward U}
  {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
  {W : EventInterval} {arrival : ℤ} {gap margin minWidth slotNeed : ℕ}
  (Q : OrientedUnaryParkingPlan (P := P) T A J obstacle W arrival gap margin minWidth slotNeed)
  {lo hi : ℤ} {C : LiteralMovieChronology lo hi M} (k : Fin C.count)
  (hSource : ∀ p, (C.cell k.val).lower ≤ (T.orientedParkingClip p).start)
  (hStart : (C.cell k.val).lower ≤ W.lower) (hEnd : W.upper ≤ (C.cell k.val).upper)
  (hArrival : hi ≤ arrival)

def toOutsideCellBatch : OutsideCellBatch C movie A.finsetCells k where
  count := T.count
  original p := Q.steps.X ⟨p, Finset.mem_univ _⟩
  parked p := Q.steps.Y ⟨p, Finset.mem_univ _⟩
  original_start p := by
    rw [Q.steps.sourceExact]
    exact hSource p
  original_end p := (Q.steps.temporal_bounds ⟨p, Finset.mem_univ _⟩).2.1.trans hEnd
  parked_start p := hStart.trans (Q.steps.temporal_bounds ⟨p, Finset.mem_univ _⟩).2.2
  parked_cut p := by
    rw [Q.steps.afterCut]
    have hIndex : unaryOrder (Finset.univ : Finset (Fin T.count)) p < Q.chronology.count :=
      Q.count.symm ▸ unaryOrder_lt (Finset.mem_univ p)
    exact (Q.chronology.cell_bounds hIndex).2.trans hEnd
  parked_end p := by
    have he := congrArg PeriodicMovieClip.start (Q.steps.parkedExact ⟨p, Finset.mem_univ _⟩)
    change (Q.steps.Y ⟨p, Finset.mem_univ _⟩).arrival = arrival at he
    rwa [he]
  parked_inside p := by
    rw [Q.steps.departingExact]
    exact (Q.parking.nested p (Finset.mem_univ _)).finsetCells_subset

theorem toOutsideCellBatch_source (p : Fin T.count) :
    ((Q.toOutsideCellBatch k hSource hStart hEnd hArrival).original p).outgoing =
      T.orientedParkingClip p := Q.steps.sourceExact ⟨p, Finset.mem_univ _⟩

theorem toOutsideCellBatch_parked (p : Fin T.count) :
    ((Q.toOutsideCellBatch k hSource hStart hEnd hArrival).parked p).outgoing.footprint =
      (Q.parking.parked p).footprint := by
  change (Q.steps.Y ⟨p, Finset.mem_univ _⟩).outgoing.footprint = _
  rw [Q.steps.departingExact]
  rfl

theorem toOutsideCellBatch_positive (p : Fin T.count) :
    FiniteRegionTiling P ((Q.toOutsideCellBatch k hSource hStart hEnd hArrival).original p).cells ∧
      FiniteRegionTiling P ((Q.toOutsideCellBatch k hSource hStart hEnd hArrival).parked p).cells :=
  ⟨Q.steps.Xpositive ⟨p, Finset.mem_univ _⟩, Q.steps.Ypositive ⟨p, Finset.mem_univ _⟩⟩

theorem toOutsideCellBatch_strict_edge (hMinimum : 0 < minWidth) (p : Fin T.count) :
    let B := Q.toOutsideCellBatch k hSource hStart hEnd hArrival
    (B.original p).arrival + ((B.original p).arrivalWidth : ℤ) < (C.cell k.val).upper ∧
      (B.parked p).outgoing.start < (C.cell k.val).upper := by
  have h := Q.steps.strict_final_temporal_bounds hMinimum ⟨p, Finset.mem_univ _⟩
  exact ⟨h.1.trans_le hEnd, h.2.trans_le hEnd⟩

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan
