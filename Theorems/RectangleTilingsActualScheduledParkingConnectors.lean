import Theorems.RectangleTilingsScheduledUnaryParking

/-!
# Periodic connectors for the original event ports

An early slot height suffices for every port. The number of slots and
the size of the parking room are chosen from the later catalogue
bounds. The output retains the actual emitted and parked clips.
-/

set_option autoImplicit false
set_option maxHeartbeats 5600000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

namespace ProjectedArray.LiteralMoviePorts

theorem orientedParkingClip_transverse {M : ℕ+} {movie : Fin 4} {face : ℤ}
    {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}
    (T : LiteralMoviePorts M movie face upper bound forward U) (p : Fin T.count)
    (j : Fin 3) (hj : j ≠ (T.orientedParkingClip p).normal) :
    0 < (T.orientedParkingClip p).footprint.upper j - (T.orientedParkingClip p).footprint.lower j ∧
      (T.orientedParkingClip p).footprint.upper j - (T.orientedParkingClip p).footprint.lower j ≤ (upper : ℤ) := by
  apply T.transverse p
  intro h
  apply hj
  change j ≠ T.clipNormal p at hj
  exact Fin.succAbove_right_injective (h.trans (T.clipNormal_eq p).symm)

theorem exists_uniform_orientedParkingConnectors {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ X ∈ P, ∀ j, (X j : ℕ) ∣ (M : ℕ)) (minWidth : ℕ) :
    ∃ transverse slot : ℕ, 0 < transverse ∧ 0 < slot ∧
      2 * (minWidth + (M : ℕ)) ≤ slot ∧ (M : ℕ) ∣ slot ∧
    ∀ (upper bound obstacleCount obstacleWidth gap margin : ℕ),
    ∃ L : ℕ, 0 < L ∧
    ∀ {κ : Type} {face : ℤ} {forward : Bool} {U : Finset (Site 4)}
      (T : LiteralMoviePorts M movie face upper bound forward U)
      (W : EventInterval) (ambient : HalfOpenLatticeBox 3) (J : Finset κ)
      (obstacle : κ → HalfOpenLatticeBox 3),
      let V := W.movieOriented forward
      0 < T.count → bound * slot ≤ W.width → (M : ℕ) ∣ W.width →
      V.lower = (if forward then face else -face) →
      J.card ≤ obstacleCount →
      (∀ p, (T.orientedParkingClip p).footprint.IsNestedIn ambient) →
      (∀ p, ∀ j ≠ (T.orientedParkingClip p).normal,
        (transverse : ℤ) ≤ (T.orientedParkingClip p).footprint.upper j -
          (T.orientedParkingClip p).footprint.lower j) →
      (∀ q ∈ J, ∃ n : Fin 3, ∀ j ≠ n, (obstacle q).upper j - (obstacle q).lower j ≤ (obstacleWidth : ℤ)) →
      (∀ j, (L : ℤ) ≤ ambient.upper j - ambient.lower j) →
      ∃ R : FixedRunParking M movie ambient Finset.univ T.orientedParkingClip J obstacle gap margin,
      ∃ D : LiteralMovieChronology V.lower V.upper M,
      ∃ hCount : D.count = (Finset.univ : Finset (Fin T.count)).card,
      ∃ E : FixedRunParking.UnaryParkingConnectors (P := P) R D hCount V.upper minWidth,
        (∀ p, (E.X p).outgoing.movieCells =
          if forward then (T.box p.val).finsetCells else reflectRegion movie 0 (T.box p.val).finsetCells) ∧
        (∀ k < D.count, slot ≤ (D.cell k).width) := by
  obtain ⟨transverse, hTransverse, connect⟩ := FixedRunParking.exists_unaryParkingConnectors hP movie
  obtain ⟨slot, hSlot, hMin, hPeriod, plan⟩ := exists_uniformUnaryParkingChronology M
    (2 * (minWidth + (M : ℕ)))
  refine ⟨transverse, slot, hTransverse, hSlot, hMin, hPeriod, ?_⟩
  intro upper bound obstacleCount obstacleWidth gap margin
  obtain ⟨L, hL, park⟩ := exists_uniform_fixedRunParking M movie bound obstacleCount upper obstacleWidth gap margin
  refine ⟨L, hL, ?_⟩
  intro κ face forward U T W ambient J obstacle V hCount hRoom hWPeriod hLower hJ hInside hWidths hObs hSize
  let I : Finset (Fin T.count) := Finset.univ
  have hCard : I.card = T.count := by simp [I]
  obtain ⟨R⟩ := park ambient I T.orientedParkingClip J obstacle
    (hCard.symm ▸ T.count_le) hJ (fun p _ => hInside p) (fun p _ j hj => (T.orientedParkingClip_transverse p j hj).2)
    hObs hSize
  have hFit : T.count * slot ≤ V.width := by
    rw [W.movieOriented_width forward]
    exact (Nat.mul_le_mul_right _ T.count_le).trans hRoom
  have hPhase : V.upper ≡ V.lower [ZMOD (M : ℤ)] := W.movieOriented_finish_phase forward M hWPeriod
  obtain ⟨D, hN, hD, _⟩ := plan T.count V.lower V.upper (Or.inl hCount)
    ((Int.ofNat_le.mpr hFit).trans_eq V.width_cast) hPhase
  have hN' : D.count = I.card := hN.trans hCard.symm
  have hFace (p : Fin T.count) : (T.orientedParkingClip p).start +
      ((T.orientedParkingClip p).width : ℤ) = V.lower :=
    (T.orientedParkingClip_end p).trans hLower.symm
  obtain ⟨E⟩ := connect M hM R D hN' V.upper minWidth
    (fun p _ => by rw [hFace p]; exact ⟨le_rfl, Int.ModEq.refl _⟩)
    le_rfl (Int.ModEq.refl _) (fun k hk => hMin.trans (hD k hk)) (fun p _ j hj => hWidths p j hj)
  refine ⟨R, D, hN', E, ?_, hD⟩
  intro p
  rw [E.sourceExact p, T.orientedParkingClip_region p.val]

end ProjectedArray.LiteralMoviePorts
end ContinuousRectangleTilings
