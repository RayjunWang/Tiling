import Theorems.RectangleTilingsPositiveSpineSingletonPlan
import Theorems.RectangleTilingsTwoEndedSingletonParkedCollector

/-! Store the actual original-key plan in the collector phase datatype.
Its positive native complement is exactly the one proved by the spine
adapter, with no relabeling of physical or terminal owners.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.SingletonParkedPhasePlan

variable {ν ε τ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {A : HalfOpenLatticeBox 3} {time : ℤ} {height : ℕ} {r : CollectorPhaseGroup M}
  {pad : ℕ} {window : SelectedLiteralPhaseWindow A r pad}
  {I : Finset ν} {W : ν → HalfOpenLatticeBox 3} {J : Finset ε} {E : ε → HalfOpenLatticeBox 3}
  {physical raw : Finset (Site 3)} {S : Finset τ} {clip : τ → PeriodicMovieClip M movie} {upper : τ → Bool}
  {minimum nativeCount carrierCount oldBound oldClear C mesh : ℕ}

def asCollectorPhase
    (H : SingletonParkedPhasePlan P M movie r.1 A time height window.start window.n
      I W J E physical raw S clip upper minimum nativeCount carrierCount oldBound oldClear C mesh) :
    SingletonParkedCollectorPhase P M movie A physical raw S clip upper time height r
      minimum nativeCount carrierCount oldBound oldClear C mesh where
  nativeKey := ν
  foreignKey := ε
  pad := pad
  window := window
  I := I
  W := W
  J := J
  E := E
  geometry := H

theorem asCollectorPhase_nativeComplement
    (H : SingletonParkedPhasePlan P M movie r.1 A time height window.start window.n
      I W J E physical raw S clip upper minimum nativeCount carrierCount oldBound oldClear C mesh) :
    H.asCollectorPhase.nativeComplement =
      (((phaseCapCells A r.1 window.start window.finish ∪ I.biUnion (fun p => (W p).finsetCells)) \ physical) \
        J.biUnion (fun p => (E p).finsetCells)) := rfl

theorem asCollectorPhase_positive
    (H : SingletonParkedPhasePlan P M movie r.1 A time height window.start window.n
      I W J E physical raw S clip upper minimum nativeCount carrierCount oldBound oldClear C mesh)
    (hPositive : FiniteRegionTiling (deleteAxisPalette P movie)
      (((phaseCapCells A r.1 window.start window.finish ∪ I.biUnion (fun p => (W p).finsetCells)) \ physical) \
        J.biUnion (fun p => (E p).finsetCells))) :
    FiniteRegionTiling (deleteAxisPalette P movie) H.asCollectorPhase.nativeComplement := hPositive

end ContinuousRectangleTilings.SingletonParkedPhasePlan
