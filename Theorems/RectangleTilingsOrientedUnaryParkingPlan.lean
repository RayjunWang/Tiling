import Theorems.RectangleTilingsScheduledUnaryParking
import Theorems.RectangleTilingsUnaryParkingArrayStage
import Theorems.RectangleTilingsUniformGroupedUnaryProcessor

/-! Choose one set of real destinations and the original connectors for
a scheduled nonempty port family on its literal oriented time window. -/

set_option autoImplicit false
set_option maxHeartbeats 5900000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

open scoped Classical

structure OrientedUnaryParkingPlan {κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
    (T : LiteralMoviePorts M movie face upper countBound forward U)
    (A : HalfOpenLatticeBox 3) (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
    (W : EventInterval) (arrival : ℤ) (gap margin minWidth slotNeed : ℕ) where
  parking : FixedRunParking M movie A (Finset.univ : Finset (Fin T.count)) T.orientedParkingClip J obstacle gap margin
  chronology : LiteralMovieChronology W.lower W.upper M
  count : chronology.count = (Finset.univ : Finset (Fin T.count)).card
  steps : FixedRunParking.UnaryParkingConnectors (P := P) parking chronology count arrival minWidth
  slot_width : ∀ k < chronology.count, slotNeed ≤ (chronology.cell k).width
  source_end : ∀ p : Fin T.count, (T.orientedParkingClip p).start + ((T.orientedParkingClip p).width : ℤ) = W.lower

theorem exists_uniform_orientedUnaryParkingPlan_four {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ transverse : ℕ, 0 < transverse ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
      (countBound obstacleCount rawBound obstacleBound gap margin minWidth slotNeed : ℕ),
    ∃ slot room : ℕ, 0 < slot ∧ (M : ℕ) ∣ slot ∧ 0 < room ∧
    ∀ {κ : Type} {face : ℤ} {upper : ℕ} {forward : Bool} {U : Finset (Site 4)}
      (T : LiteralMoviePorts M movie face upper countBound forward U)
      (A : HalfOpenLatticeBox 3) (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
      (W : EventInterval) (arrival : ℤ),
    0 < T.count → J.card ≤ obstacleCount →
    (∀ j, (room : ℤ) ≤ A.upper j - A.lower j) →
    W.lower = (if forward then face else -face) → countBound * slot ≤ W.width → (M : ℕ) ∣ W.width →
    W.upper ≤ arrival → W.upper ≡ arrival [ZMOD (M : ℤ)] →
    (∀ p, (T.orientedParkingClip p).footprint.IsNestedIn A) →
    (∀ p j, j ≠ (T.orientedParkingClip p).normal →
      (transverse : ℤ) ≤ (T.orientedParkingClip p).footprint.upper j - (T.orientedParkingClip p).footprint.lower j ∧
      (T.orientedParkingClip p).footprint.upper j - (T.orientedParkingClip p).footprint.lower j ≤ (rawBound : ℤ)) →
    (∀ i ∈ J, ∃ n : Fin 3, ∀ j ≠ n, (obstacle i).upper j - (obstacle i).lower j ≤ (obstacleBound : ℤ)) →
    Nonempty (OrientedUnaryParkingPlan (P := P) T A J obstacle W arrival gap margin minWidth slotNeed) := by
  obtain ⟨transverse, hTransverse, make⟩ := FixedRunParking.exists_unaryParkingConnectors hP movie
  refine ⟨transverse, hTransverse, ?_⟩
  intro M hM countBound obstacleCount rawBound obstacleBound gap margin minWidth slotNeed
  let need := max slotNeed (2 * (minWidth + (M : ℕ)))
  obtain ⟨slot, hSlot, hNeed, hPeriod, chrono⟩ := exists_uniformUnaryParkingChronology M need
  obtain ⟨room, hRoom, park⟩ := exists_uniform_fixedRunParking M movie countBound obstacleCount rawBound obstacleBound gap margin
  refine ⟨slot, room, hSlot, hPeriod, hRoom, ?_⟩
  intro κ face upper forward U T A J obstacle W arrival hPos hCount hWide hFace hTime hWP hArrive hArrivePhase
    hNest hWidth hObstacle
  let I : Finset (Fin T.count) := Finset.univ
  have hI : I.card = T.count := by simp [I]
  obtain ⟨R⟩ := park A I T.orientedParkingClip J obstacle (hI.symm ▸ T.count_le) hCount
    (fun p _ => hNest p) (fun p _ j hj => (hWidth p j hj).2) hObstacle hWide
  have hWPhase : W.upper ≡ W.lower [ZMOD (M : ℤ)] := by
    have hInt : (M : ℤ) ∣ (W.width : ℤ) := Int.natCast_dvd_natCast.mpr hWP
    rw [W.width_cast] at hInt
    exact (Int.modEq_iff_dvd.mpr hInt).symm
  have hFit : ((T.count * slot : ℕ) : ℤ) ≤ W.upper - W.lower := by
    rw [← W.width_cast]
    exact Int.ofNat_le.mpr ((Nat.mul_le_mul_right slot T.count_le).trans hTime)
  obtain ⟨C, hC, hCells, _⟩ := chrono T.count W.lower W.upper (Or.inl hPos) hFit hWPhase
  have hKeys : C.count = I.card := hC.trans hI.symm
  have hEnd (p : Fin T.count) : (T.orientedParkingClip p).start + ((T.orientedParkingClip p).width : ℤ) = W.lower :=
    (T.orientedParkingClip_end p).trans hFace.symm
  obtain ⟨D⟩ := make M hM R C hKeys arrival minWidth
    (fun p _ => ⟨(hEnd p).le, (hEnd p).symm ▸ Int.ModEq.refl W.lower⟩)
    hArrive hArrivePhase (fun k hk => ((le_max_right _ _).trans hNeed).trans (hCells k hk))
    (fun p _ j hj => (hWidth p j hj).1)
  exact ⟨⟨R, C, hKeys, D, fun k hk => ((le_max_left _ _).trans hNeed).trans (hCells k hk), hEnd⟩⟩

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

