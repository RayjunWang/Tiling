import Theorems.RectangleTilingsSourceIndependentParking
import Theorems.RectangleTilingsOrientedFixedParkingConnectors
import Theorems.RectangleTilingsMachineEmitterUnaryGeometry

/-! An actual emitted batch uses its own keys in the fixed parking bank. -/
set_option autoImplicit false
set_option maxHeartbeats 7800000
noncomputable section

namespace ContinuousRectangleTilings.PreselectedTransverseLanes

open ProjectedArray
open scoped Classical

variable {ι κ ν : Type} {mesh : ℕ+} {phase : Site 3} {B : HalfOpenLatticeBox 3}
  {I : Finset ι} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}

/-- The same exact envelopes can be used with a smaller numerical gap
when a local connector needs less clearance than the exterior atlas. -/
def withGap (L : PreselectedTransverseLanes mesh phase B I J O side gap margin)
    (localGap : ℕ) (hGap : localGap ≤ gap) :
    PreselectedTransverseLanes mesh phase B I J O side localGap margin where
  box := L.box
  nested := L.nested
  normal_lower := L.normal_lower
  normal_upper := L.normal_upper
  transverse_width := L.transverse_width
  transverse_phase := L.transverse_phase
  transverse_margin := L.transverse_margin
  clears_obstacles := fun p hp q hq => (L.clears_obstacles p hp q hq).lower_gap (Int.ofNat_le.mpr hGap)
  separated := fun p hp q hq hne => (L.separated hp hq hne).lower_gap (Int.ofNat_le.mpr hGap)

def pullbackKeys (L : PreselectedTransverseLanes mesh phase B I J O side gap margin)
    (S : Finset ν) (key : ν ↪ ι) (hKey : ∀ q ∈ S, key q ∈ I) :
    PreselectedTransverseLanes mesh phase B S J O side gap margin where
  box := fun q => L.box (key q.1, q.2)
  nested := fun q hq => L.nested (key q.1, q.2) (hKey q.1 hq)
  normal_lower := fun q hq => L.normal_lower (key q.1, q.2) (hKey q.1 hq)
  normal_upper := fun q hq => L.normal_upper (key q.1, q.2) (hKey q.1 hq)
  transverse_width := fun q hq => L.transverse_width (key q.1, q.2) (hKey q.1 hq)
  transverse_phase := fun q hq => L.transverse_phase (key q.1, q.2) (hKey q.1 hq)
  transverse_margin := fun q hq => L.transverse_margin (key q.1, q.2) (hKey q.1 hq)
  clears_obstacles := fun q hq => L.clears_obstacles (key q.1, q.2) (hKey q.1 hq)
  separated := by
    intro p hp q hq hpq
    apply L.separated (Finset.mem_product.mpr ⟨hKey _ (Finset.mem_product.mp hp).1, Finset.mem_univ _⟩)
      (Finset.mem_product.mpr ⟨hKey _ (Finset.mem_product.mp hq).1, Finset.mem_univ _⟩)
    intro h
    exact hpq (Prod.ext (key.injective (congrArg Prod.fst h)) (congrArg (fun x : ι × Fin 3 => x.2) h))

/-- Batch reindexing refers to the same exact transverse address, including
the residue correction calculated when the source actually becomes known. -/
theorem pullbackKeys_sourceShift {M : ℕ+} {movie : Fin 4}
    (L : PreselectedTransverseLanes mesh phase B I J O side gap margin)
    (S : Finset ν) (key : ν ↪ ι) (hKey : ∀ q ∈ S, key q ∈ I)
    (slack : ℕ) (source : ν → PeriodicMovieClip M movie) (global : ι → PeriodicMovieClip M movie)
    (p : ν) (hOriginal : source p = global (key p)) :
    (L.pullbackKeys S key hKey).sourceShift slack source p = L.sourceShift slack global (key p) := by
  unfold sourceShift
  rw [hOriginal]
  rfl

theorem exists_uniform_orientedBatchParking_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ V ∈ P, ∀ j, (V j : ℕ) ∣ (M : ℕ)) (minWidth slotNeed : ℕ) :
    ∃ transverse slot : ℕ, 0 < transverse ∧ 0 < slot ∧ slotNeed ≤ slot ∧ (M : ℕ) ∣ slot ∧
    ∀ {ι κ : Type} {mesh : ℕ+} {phase : Site 3} {B : HalfOpenLatticeBox 3}
      {I : Finset ι} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
      (L : PreselectedTransverseLanes mesh phase B I J O side gap margin)
      {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
      (T : LiteralMoviePorts M movie face upper countBound forward U)
      (key : Fin T.count ↪ ι) (hKey : ∀ p, key p ∈ I)
      (W : EventInterval) (arrival : ℤ) (slack : ℕ),
    0 < T.count → W.lower = (if forward then face else -face) →
    T.count * slot ≤ W.width → (M : ℕ) ∣ W.width →
    W.upper ≤ arrival → W.upper ≡ arrival [ZMOD (M : ℤ)] →
    upper + (M : ℕ) + 2 * slack ≤ side → gap ≤ slack →
    (∀ p, (T.orientedParkingClip p).footprint.IsNestedIn B) →
    (∀ p j, j ≠ (T.orientedParkingClip p).normal →
      (transverse : ℤ) ≤ (T.orientedParkingClip p).footprint.upper j -
        (T.orientedParkingClip p).footprint.lower j) →
    (∀ p q, q ∈ I → ∀ n, Disjoint (L.box (q, n)).finsetCells
      (T.orientedParkingClip p).footprint.finsetCells) →
    ∃ plan : LiteralMoviePorts.OrientedUnaryParkingPlan (P := P) T B J O W arrival gap margin minWidth slotNeed,
      (∀ p, (plan.parking.parked p).footprint.IsNestedIn (L.box (key p, (T.orientedParkingClip p).normal))) ∧
      (∀ p, plan.parking.shift p =
        (L.pullbackKeys Finset.univ key (fun q _ => hKey q)).sourceShift slack T.orientedParkingClip p) := by
  obtain ⟨transverse, slot, hTrans, hSlot, hNeed, hPeriod, build⟩ :=
    LiteralMoviePorts.exists_uniform_orientedConnectors_of_fixedParking_four hP M movie hM minWidth slotNeed
  refine ⟨transverse, slot, hTrans, hSlot, hNeed, hPeriod, ?_⟩
  intro ι κ mesh phase B I J O side gap margin L face upper countBound forward U T key hKey W arrival slack
    hCount hFace hTime hWPeriod hArrive hArrivePhase hSize hSlack hNest hWidth hClear
  let pulled := L.pullbackKeys (Finset.univ : Finset (Fin T.count)) key (fun q _ => hKey q)
  have hPositive (p : Fin T.count) (j : Fin 3) : (T.orientedParkingClip p).footprint.lower j <
      (T.orientedParkingClip p).footprint.upper j := by
    apply lt_of_sub_pos
    by_cases hj : j = (T.orientedParkingClip p).normal
    · subst j
      exact (Int.ofNat_lt.mpr M.pos).trans_le (T.orientedParkingClip_normal_lower p)
    · exact (T.orientedParkingClip_transverse p j hj).1
  let R := pulled.toParking_of_disjoint_sources slack upper T.orientedParkingClip hSize hSlack
    (fun p _ => hNest p) (fun p _ j hj => (T.orientedParkingClip_transverse p j hj).2)
    (fun p _ j => hPositive p j) (fun p _ q _ => hClear q (key p) (hKey p) (T.orientedParkingClip p).normal)
  obtain ⟨plan, hPlan⟩ := build T B J O W arrival gap margin R hCount hFace hTime hWPeriod hArrive hArrivePhase hWidth
  refine ⟨plan, ?_, ?_⟩
  · intro p
    rw [hPlan]
    exact (pulled.sourceShift_geometry slack upper T.orientedParkingClip hSize (fun q _ => hNest q)
      (fun q _ j hj => (T.orientedParkingClip_transverse q j hj).2) p (Finset.mem_univ _)).1
  · intro p
    rw [hPlan]
    rfl

end ContinuousRectangleTilings.PreselectedTransverseLanes
