import Theorems.RectangleTilingsFixedRunParkingWaitingData
import Theorems.RectangleTilingsUnaryParkingConnectors

/-! Restrict an actual parking plan to native subboxes while preserving
its original source and each selected parked connector. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking

/-- Read a new registry with a proof that the same parked destinations clear it. -/
def withRegistry {ι κ τ : Type} {M : ℕ+} {movie : Fin 4} {ambient : HalfOpenLatticeBox 3}
    {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {gap margin : ℕ} (F : FixedRunParking M movie ambient I source J obstacle gap margin)
    (nativeKeys : Finset τ) (native : τ → HalfOpenLatticeBox 3)
    (hClear : ∀ p ∈ I, ∀ q ∈ nativeKeys, (F.parked p).footprint.SeparatedBy (native q) (gap : ℤ)) :
    FixedRunParking M movie ambient I source nativeKeys native gap margin :=
  { F with clears_obstacles := hClear }

/-- Use the same stable shifts with the exact current native registry.
The old registry still guarantees clearance at the parked destinations. -/
def withNestedRegistry {ι κ τ : Type} {M : ℕ+} {movie : Fin 4} {ambient : HalfOpenLatticeBox 3}
    {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {gap margin : ℕ} (F : FixedRunParking M movie ambient I source J obstacle gap margin)
    (nativeKeys : Finset τ) (native : τ → HalfOpenLatticeBox 3)
    (hCovered : ∀ p ∈ nativeKeys, ∃ q ∈ J, (native p).IsNestedIn (obstacle q)) :
    FixedRunParking M movie ambient I source nativeKeys native gap margin :=
  F.withRegistry nativeKeys native (F.clears_nested_obstacle gap le_rfl nativeKeys native hCovered)

def UnaryParkingConnectors.withRegistry
    {ι κ τ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {ambient : HalfOpenLatticeBox 3}
    {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {gap margin : ℕ} {F : FixedRunParking M movie ambient I source J obstacle gap margin}
    {start finish arrival : ℤ} {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card}
    {minWidth : ℕ} (D : F.UnaryParkingConnectors (P := P) C hCount arrival minWidth)
    (nativeKeys : Finset τ) (native : τ → HalfOpenLatticeBox 3)
    (hClear : ∀ p ∈ I, ∀ q ∈ nativeKeys, (F.parked p).footprint.SeparatedBy (native q) (gap : ℤ)) :
    (F.withRegistry nativeKeys native hClear).UnaryParkingConnectors (P := P) C hCount arrival minWidth :=
  ⟨D.before, D.after, D.finalWidth, D.widths, D.slotWidth, D.pairPeriod, D.X, D.Y, D.sourceExact,
    D.arrivalExact, D.departingExact, D.parkedExact, D.afterCut, D.beforeCut, D.finalCut, D.Xpositive, D.Ypositive⟩

/-- Every existing connector keeps its individual original source, occupied
fine address and time face when the active native registry is read back. -/
def UnaryParkingConnectors.withNestedRegistry
    {ι κ τ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {ambient : HalfOpenLatticeBox 3}
    {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {gap margin : ℕ} {F : FixedRunParking M movie ambient I source J obstacle gap margin}
    {start finish arrival : ℤ} {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card}
    {minWidth : ℕ} (D : F.UnaryParkingConnectors (P := P) C hCount arrival minWidth)
    (nativeKeys : Finset τ) (native : τ → HalfOpenLatticeBox 3)
    (hCovered : ∀ p ∈ nativeKeys, ∃ q ∈ J, (native p).IsNestedIn (obstacle q)) :
    (F.withNestedRegistry nativeKeys native hCovered).UnaryParkingConnectors (P := P) C hCount arrival minWidth :=
  D.withRegistry nativeKeys native (F.clears_nested_obstacle gap le_rfl nativeKeys native hCovered)

end ContinuousRectangleTilings.FixedRunParking
