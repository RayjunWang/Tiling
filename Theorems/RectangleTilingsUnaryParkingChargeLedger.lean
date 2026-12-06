import Theorems.RectangleTilingsUnaryParkingExactBoundaries
import Theorems.RectangleTilingsSingleMoveChargeReadback
import Theorems.RectangleTilingsTerminalStreamCharge

/-! The actual outgoing parked source has the exact original charge.
The complementary arrival at the other end has the opposite charge. -/

set_option autoImplicit false
set_option maxHeartbeats 5700000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open StraightMovieBridge
open scoped Classical

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish arrival : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount arrival minWidth)

theorem exact_parked_charges
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (p : ↥I) :
    finiteRegionCharge P (D.Y p).outgoing.movieCells = finiteRegionCharge P (source p.val).movieCells ∧
    finiteRegionCharge P (source p.val).movieCells + finiteRegionCharge P (D.Y p).incoming.movieCells = 0 := by
  let k := unaryOrder I p.val
  have hk : k < C.count := (index (C := C) (hCount := hCount) p).isLt
  let W := C.cell k
  have hFirst := (D.X p).endpoint_charges_zero hP hM
  have hLast := (D.Y p).endpoint_charges_zero hP hM
  have hRec := (source p.val).recodingSingleClip_slicePair hP hM (R.shift p.val) W.lower W.width
    (D.before p) (D.after p) (C.cell_width_dvd hk) (R.shift_periodic p.val p.property)
    (R.normal_fixed p.val p.property) (D.pairPeriod p) (D.slotWidth p)
  have hPair : finiteRegionCharge P (D.X p).incoming.movieCells + finiteRegionCharge P (D.Y p).outgoing.movieCells = 0 := by
    rw [D.arrivalExact p, D.departingExact p]
    have hDis := hRec.1
    have hZero := hRec.2.1
    rw [finiteRegionCharge_union _ _ _ hDis] at hZero
    exact hZero
  rw [D.sourceExact p] at hFirst
  have hSame : finiteRegionCharge P (D.Y p).outgoing.movieCells = finiteRegionCharge P (source p.val).movieCells := by
    linear_combination (norm := abel) hPair - hFirst
  exact ⟨hSame, hSame ▸ hLast⟩

theorem parked_arrival_normalSupport (p : ↥I) :
    (D.Y p).incoming.phaseGroup = (source p.val).phaseGroup ∧
    (D.Y p).incoming.normalStart = (source p.val).normalStart ∧
    (D.Y p).incoming.normalLength = (source p.val).normalLength := by
  rw [D.parkedExact p]
  obtain ⟨hStart, hLength⟩ := R.normalSupport p.val p.property
  refine ⟨?_, hStart, hLength⟩
  exact PeriodicMovieClip.phaseGroup_congr_normal rfl hStart

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors
