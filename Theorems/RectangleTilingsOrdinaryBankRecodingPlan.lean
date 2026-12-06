import Theorems.RectangleTilingsMachineCollarArrivalReadback
import Theorems.RectangleTilingsOrdinaryRegistryBankClearance
import Theorems.RectangleTilingsCausalOutsideBankCertificate

/-! Bind one scheduled parking plan to the native columns and actual array
and rod footprints. The selected bank destination and connectors stay exact. -/
set_option autoImplicit false
set_option maxHeartbeats 5800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

open scoped Classical

variable {τ κ ι σ : Type} {P : Finset (Box 4)} {M mesh : ℕ+} {movie : Fin 4}
  {phase : Site 3} {B : HalfOpenLatticeBox 3} {keys : Finset τ}
  {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
  (L : PreselectedTransverseLanes mesh phase B keys J O side gap margin)
  {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  {T : LiteralMoviePorts M movie face upper countBound forward U}
  {W : EventInterval} {arrival : ℤ} {minWidth slotNeed scale : ℕ}
  (Q : OrientedUnaryParkingPlan (P := P) T B J O W arrival gap margin minWidth slotNeed)
  (key : Fin T.count → τ) (hKey : ∀ p, key p ∈ keys)
  (hDest : ∀ p, (Q.parking.parked p).footprint.IsNestedIn (L.box (key p, (T.orientedParkingClip p).normal)))
  (nativeKeys : Finset ι) (native : ι → HalfOpenLatticeBox 3)
  (held : ArrayBoundary P movie scale) (fixed : Finset σ) (clip : σ → PeriodicMovieClip M movie)
  (before : σ → τ)
  (hNative : ∀ q ∈ nativeKeys, ∃ j ∈ J, (native q).IsNestedIn (O j))
  (hHeld : ∀ q ∈ held.carriers, ∃ j ∈ J, (arrayFootprint movie (held.atom q) scale).IsNestedIn (O j))
  (hFixed : ∀ q ∈ fixed, before q ∈ keys ∧
    (clip q).footprint.IsNestedIn (L.box (before q, (clip q).normal)))
  (hCausal : ∀ p q, q ∈ fixed → before q ≠ key p)

def withBankRecodingRegistry :
    OrientedUnaryParkingPlan (P := P) T B (OrdinaryRecodingRegistry.keys nativeKeys held fixed)
      (OrdinaryRecodingRegistry.box native held clip) W arrival gap margin minWidth slotNeed :=
  Q.withRegistry _ _ (fun p => L.destination_clear_recodeRegistry (hKey p) (hDest p)
    nativeKeys native held fixed clip before hNative hHeld
    (fun q hq => ⟨(hFixed q hq).1, hCausal p q hq, (hFixed q hq).2⟩))

@[simp] theorem withBankRecodingRegistry_shift (p : Fin T.count) :
    (Q.withBankRecodingRegistry L key hKey hDest nativeKeys native held fixed clip before
      hNative hHeld hFixed hCausal).parking.shift p = Q.parking.shift p := rfl

@[simp] theorem withBankRecodingRegistry_parked (p : Fin T.count) :
    (Q.withBankRecodingRegistry L key hKey hDest nativeKeys native held fixed clip before
      hNative hHeld hFixed hCausal).parking.parked p = Q.parking.parked p := rfl

@[simp] theorem withBankRecodingRegistry_original (p : Fin T.count) :
    (Q.withBankRecodingRegistry L key hKey hDest nativeKeys native held fixed clip before
      hNative hHeld hFixed hCausal).steps.X ⟨p, Finset.mem_univ _⟩ = Q.steps.X ⟨p, Finset.mem_univ _⟩ := rfl

theorem withBankRecodingRegistry_batch {start finish : ℤ}
    {C : LiteralMovieChronology start finish M} (k : Fin C.count)
    (hSource : ∀ p, (C.cell k.val).lower ≤ (T.orientedParkingClip p).start)
    (hStart : (C.cell k.val).lower ≤ W.lower) (hEnd : W.upper ≤ (C.cell k.val).upper)
    (hArrival : finish ≤ arrival) :
    (Q.withBankRecodingRegistry L key hKey hDest nativeKeys native held fixed clip before
      hNative hHeld hFixed hCausal).toOutsideCellBatch k hSource hStart hEnd hArrival =
        Q.toOutsideCellBatch k hSource hStart hEnd hArrival := rfl

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan
