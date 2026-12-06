import Theorems.RectangleTilingsPositiveParkedChainFamily
import Theorems.RectangleTilingsParkingArrayRepresentatives

/-! The source-side bridge stops within its own parking collar, and the
parked-side bridge begins there. The bounds remain true when the latter
is extended to the actual collector slot. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish arrival : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount arrival minWidth)

theorem temporal_bounds (p : ↥I) :
    (D.X p).outgoing.start = (source p.val).start ∧
    (D.X p).arrival + ((D.X p).arrivalWidth : ℤ) ≤ finish ∧
    start ≤ (D.Y p).outgoing.start := by
  have hk : unaryOrder I p.val < C.count := hCount.symm ▸ unaryOrder_lt p.property
  let W := C.cell (unaryOrder I p.val)
  have hs : start ≤ W.lower ∧ W.upper ≤ finish := C.cell_bounds hk
  have hWidth := W.width_cast
  have hBefore := Int.ofNat_le.mpr ((Nat.le_add_right _ _).trans (D.slotWidth p) :
    D.before p ≤ W.width)
  have hAfter := Int.ofNat_le.mpr ((Nat.le_add_left _ _).trans (D.slotWidth p) :
    D.after p ≤ W.width)
  have hIn := D.arrivalExact p
  have hOut := D.departingExact p
  refine ⟨congrArg PeriodicMovieClip.start (D.sourceExact p), ?_, ?_⟩
  · have ht : (D.X p).arrival = W.lower := congrArg PeriodicMovieClip.start hIn
    have hw : (D.X p).arrivalWidth = D.before p := congrArg PeriodicMovieClip.width hIn
    rw [ht, hw]
    omega
  · have ht : (D.Y p).outgoing.start = W.lower + ((W.width : ℕ) : ℤ) - (D.after p : ℤ) :=
      congrArg PeriodicMovieClip.start hOut
    rw [ht]
    omega

theorem temporal_bounds_with_collector (left : ℤ) (Y : ↥I → StraightMovieBridge M movie)
    (hSource : ∀ p ∈ I, left ≤ (source p).start)
    (hParked : ∀ p, (Y p).outgoing = (D.Y p).outgoing) (hLeft : left ≤ start)
    (p : ↥I) :
    (left ≤ (D.X p).outgoing.start ∧ (D.X p).arrival + ((D.X p).arrivalWidth : ℤ) ≤ finish) ∧
    left ≤ (Y p).outgoing.start := by
  have h := D.temporal_bounds p
  refine ⟨⟨h.1.symm ▸ hSource p.val p.property, h.2.1⟩, ?_⟩
  rw [hParked p]
  exact hLeft.trans h.2.2

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors
