import Theorems.RectangleTilingsMachineUnaryCollectorTiming
import Theorems.RectangleTilingsOrientedFixedParkingConnectors
import Theorems.RectangleTilingsActualScheduledParkingConnectors

/-! The actual centered machine faces determine the keys and clocks of
both unary parking collars. Empty families retain their literal widths. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

structure BilateralMachineUnaryParking {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {start : ℤ} {H middle collar center leftWidth rightWidth leftBound rightBound : ℕ}
    {FL FR : Finset (Site 4)} {κ : Type}
    (Q : MachineRecodingTiming M start H middle collar center)
    (L : LiteralMoviePorts M movie (start + (H : ℤ)) leftWidth leftBound true FL)
    (R : LiteralMoviePorts M movie (start + ((H + middle : ℕ) : ℤ)) rightWidth rightBound false FR)
    (A : HalfOpenLatticeBox 3) (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
    (gap margin minWidth slotNeed : ℕ) where
  left : FixedRunParking M movie A Finset.univ L.orientedParkingClip J obstacle gap margin
  right : FixedRunParking M movie A Finset.univ R.orientedParkingClip J obstacle gap margin
  separated : ∀ p q, (left.parked p).footprint.SeparatedBy (right.parked q).footprint (gap : ℤ)
  leftClearsRightSource : ∀ p q,
    (left.parked p).footprint.SeparatedBy (R.orientedParkingClip q).footprint (gap : ℤ)
  rightClearsLeftSource : ∀ p q,
    (right.parked q).footprint.SeparatedBy (L.orientedParkingClip p).footprint (gap : ℤ)
  leftPlan : 0 < L.count →
    ∃ plan : LiteralMoviePorts.OrientedUnaryParkingPlan (P := P) L A J obstacle Q.left
      Q.left.upper gap margin minWidth slotNeed, plan.parking = left
  rightPlan : 0 < R.count →
    ∃ plan : LiteralMoviePorts.OrientedUnaryParkingPlan (P := P) R A J obstacle (Q.right.movieOriented false)
      (Q.right.movieOriented false).upper gap margin minWidth slotNeed, plan.parking = right

theorem exists_uniform_bilateralMachineUnaryParking_earlyTransverse_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ X ∈ P, ∀ j, (X j : ℕ) ∣ (M : ℕ)) :
    ∃ transverse : ℕ, 0 < transverse ∧ ∀ minWidth slotNeed : ℕ,
    ∃ slot : ℕ, 0 < slot ∧ slotNeed ≤ slot ∧ (M : ℕ) ∣ slot ∧
    ∀ leftBound rightBound obstacleCount sourceBound obstacleBound gap margin : ℕ,
      ∃ room : ℕ, 0 < room ∧
      ∀ {start : ℤ} {H middle collar center leftWidth rightWidth : ℕ}
        {FL FR : Finset (Site 4)} {κ : Type}
        (Q : MachineRecodingTiming M start H middle collar center)
        (L : LiteralMoviePorts M movie (start + (H : ℤ)) leftWidth leftBound true FL)
        (R : LiteralMoviePorts M movie (start + ((H + middle : ℕ) : ℤ)) rightWidth rightBound false FR)
        (A : HalfOpenLatticeBox 3) (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3),
      leftWidth ≤ sourceBound → rightWidth ≤ sourceBound →
      leftBound * slot ≤ collar → rightBound * slot ≤ collar → (M : ℕ) ∣ collar →
      (∀ j, (room : ℤ) ≤ A.upper j - A.lower j) → J.card ≤ obstacleCount →
      (∀ p, (L.orientedParkingClip p).footprint.IsNestedIn A) →
      (∀ p, (R.orientedParkingClip p).footprint.IsNestedIn A) →
      (∀ p j, j ≠ (L.orientedParkingClip p).normal →
        (transverse : ℤ) ≤ (L.orientedParkingClip p).footprint.upper j -
          (L.orientedParkingClip p).footprint.lower j) →
      (∀ p j, j ≠ (R.orientedParkingClip p).normal →
        (transverse : ℤ) ≤ (R.orientedParkingClip p).footprint.upper j -
          (R.orientedParkingClip p).footprint.lower j) →
      (∀ i ∈ J, ∃ n : Fin 3, ∀ j ≠ n,
        (obstacle i).upper j - (obstacle i).lower j ≤ (obstacleBound : ℤ)) →
      Nonempty (BilateralMachineUnaryParking (P := P) Q L R A J obstacle gap margin minWidth slotNeed) := by
  obtain ⟨transverse, hTransverse, connect⟩ :=
    LiteralMoviePorts.exists_uniform_orientedConnectors_of_fixedParking_earlyTransverse_four hP M movie hM
  refine ⟨transverse, hTransverse, ?_⟩
  intro minWidth slotNeed
  obtain ⟨slot, hSlot, hNeed, hSlotPeriod, connect⟩ := connect minWidth slotNeed
  refine ⟨slot, hSlot, hNeed, hSlotPeriod, ?_⟩
  intro leftBound rightBound obstacleCount sourceBound obstacleBound gap margin
  obtain ⟨room, hRoom, park⟩ := exists_uniform_bilateralFixedRunParking M movie
    leftBound rightBound obstacleCount sourceBound obstacleBound gap margin
  refine ⟨room, hRoom, ?_⟩
  intro start H middle collar center leftWidth rightWidth FL FR κ Q L R A J obstacle
    hLW hRW hLT hRT hPeriod hWide hJ hL hR hLowerL hLowerR hObs
  obtain ⟨X, Y, hXY, hXR, hYL⟩ := park A Finset.univ L.orientedParkingClip Finset.univ
    R.orientedParkingClip J obstacle (by simpa using L.count_le) (by simpa using R.count_le)
    hJ hWide (fun p _ => hL p) (fun p _ => hR p)
    (fun p _ j hj => (L.orientedParkingClip_transverse p j hj).2.trans (Int.ofNat_le.mpr hLW))
    (fun p _ j hj => (R.orientedParkingClip_transverse p j hj).2.trans (Int.ofNat_le.mpr hRW)) hObs
  refine ⟨⟨X, Y, fun p q => hXY p (Finset.mem_univ _) q (Finset.mem_univ _),
    fun p q => hXR p (Finset.mem_univ _) q (Finset.mem_univ _),
    fun p q => hYL p (Finset.mem_univ _) q (Finset.mem_univ _), ?_, ?_⟩⟩
  · intro hCount
    exact connect L A J obstacle Q.left Q.left.upper gap margin X hCount Q.left_lower
      (Q.left_width.symm ▸ (Nat.mul_le_mul_right slot L.count_le).trans hLT)
      (Q.left_width.symm ▸ hPeriod) le_rfl (Int.ModEq.refl _) hLowerL
  · intro hCount
    have hW : (Q.right.movieOriented false).width = collar :=
      (Q.right.movieOriented_width false).trans Q.right_width
    have hFace : (Q.right.movieOriented false).lower = -(start + ((H + middle : ℕ) : ℤ)) := by
      change -Q.right.upper = _
      rw [Q.right_upper]
    exact connect R A J obstacle (Q.right.movieOriented false) (Q.right.movieOriented false).upper
      gap margin Y hCount hFace (hW.symm ▸ (Nat.mul_le_mul_right slot R.count_le).trans hRT)
      (hW.symm ▸ hPeriod) le_rfl (Int.ModEq.refl _) hLowerR

theorem exists_uniform_bilateralMachineUnaryParking_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ X ∈ P, ∀ j, (X j : ℕ) ∣ (M : ℕ)) (minWidth slotNeed : ℕ) :
    ∃ transverse slot : ℕ, 0 < transverse ∧ 0 < slot ∧ slotNeed ≤ slot ∧ (M : ℕ) ∣ slot ∧
    ∀ leftBound rightBound obstacleCount sourceBound obstacleBound gap margin : ℕ,
      ∃ room : ℕ, 0 < room ∧
      ∀ {start : ℤ} {H middle collar center leftWidth rightWidth : ℕ}
        {FL FR : Finset (Site 4)} {κ : Type}
        (Q : MachineRecodingTiming M start H middle collar center)
        (L : LiteralMoviePorts M movie (start + (H : ℤ)) leftWidth leftBound true FL)
        (R : LiteralMoviePorts M movie (start + ((H + middle : ℕ) : ℤ)) rightWidth rightBound false FR)
        (A : HalfOpenLatticeBox 3) (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3),
      leftWidth ≤ sourceBound → rightWidth ≤ sourceBound →
      leftBound * slot ≤ collar → rightBound * slot ≤ collar → (M : ℕ) ∣ collar →
      (∀ j, (room : ℤ) ≤ A.upper j - A.lower j) → J.card ≤ obstacleCount →
      (∀ p, (L.orientedParkingClip p).footprint.IsNestedIn A) →
      (∀ p, (R.orientedParkingClip p).footprint.IsNestedIn A) →
      (∀ p j, j ≠ (L.orientedParkingClip p).normal →
        (transverse : ℤ) ≤ (L.orientedParkingClip p).footprint.upper j -
          (L.orientedParkingClip p).footprint.lower j) →
      (∀ p j, j ≠ (R.orientedParkingClip p).normal →
        (transverse : ℤ) ≤ (R.orientedParkingClip p).footprint.upper j -
          (R.orientedParkingClip p).footprint.lower j) →
      (∀ i ∈ J, ∃ n : Fin 3, ∀ j ≠ n,
        (obstacle i).upper j - (obstacle i).lower j ≤ (obstacleBound : ℤ)) →
      Nonempty (BilateralMachineUnaryParking (P := P) Q L R A J obstacle gap margin minWidth slotNeed) := by
  obtain ⟨transverse, hTransverse, build⟩ := exists_uniform_bilateralMachineUnaryParking_earlyTransverse_four hP M movie hM
  obtain ⟨slot, hSlot, hNeed, hPeriod, build⟩ := build minWidth slotNeed
  exact ⟨transverse, slot, hTransverse, hSlot, hNeed, hPeriod, build⟩

end ContinuousRectangleTilings.ProjectedArray
