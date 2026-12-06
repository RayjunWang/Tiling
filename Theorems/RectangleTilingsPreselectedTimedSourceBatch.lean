import Theorems.RectangleTilingsPreselectedBatchParking

/-! A cap and its adjacent event may use one parking window while keeping
different original emission faces and the same preselected bank. -/

set_option autoImplicit false
set_option maxHeartbeats 5900000
noncomputable section

namespace ContinuousRectangleTilings.PreselectedTransverseLanes

open ProjectedArray
open scoped Classical

theorem exists_uniform_timedBatchParking_earlyTransverse_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ V ∈ P, ∀ j, (V j : ℕ) ∣ (M : ℕ)) :
    ∃ transverse : ℕ, 0 < transverse ∧ ∀ minWidth slotNeed : ℕ,
    ∃ slot : ℕ, 0 < slot ∧ slotNeed ≤ slot ∧ (M : ℕ) ∣ slot ∧
    ∀ {ι κ ν : Type} [Fintype ν] {mesh : ℕ+} {phase : Site 3} {A : HalfOpenLatticeBox 3}
      {I : Finset ι} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
      (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)
      (key : ν ↪ ι) (source : ν → PeriodicMovieClip M movie) (hKey : ∀ p, key p ∈ I)
      (W : EventInterval) (arrival : ℤ) (slack upper : ℕ),
    0 < Fintype.card ν → Fintype.card ν * slot ≤ W.width → (M : ℕ) ∣ W.width →
    W.upper ≤ arrival → W.upper ≡ arrival [ZMOD (M : ℤ)] →
    upper + (M : ℕ) + 2 * slack ≤ side → gap ≤ slack →
    (∀ p, (source p).start + ((source p).width : ℤ) ≤ W.lower ∧
      (source p).start + ((source p).width : ℤ) ≡ W.lower [ZMOD (M : ℤ)]) →
    (∀ p, (source p).footprint.IsNestedIn A) →
    (∀ p j, (source p).footprint.lower j < (source p).footprint.upper j) →
    (∀ p j, j ≠ (source p).normal →
      (transverse : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j ∧
      (source p).footprint.upper j - (source p).footprint.lower j ≤ (upper : ℤ)) →
    (∀ p q, q ∈ I → ∀ n, Disjoint (L.box (q, n)).finsetCells (source p).footprint.finsetCells) →
    ∃ R : FixedRunParking M movie A (Finset.univ : Finset ν) source J O gap margin,
    ∃ C : LiteralMovieChronology W.lower W.upper M, ∃ hCount : C.count = (Finset.univ : Finset ν).card,
    Nonempty (FixedRunParking.UnaryParkingConnectors (P := P) R C hCount arrival minWidth) ∧
      (∀ p, (R.parked p).footprint.IsNestedIn (L.box (key p, (source p).normal))) ∧
      (∀ p, R.shift p = (L.pullbackKeys Finset.univ key (fun q _ => hKey q)).sourceShift slack source p) ∧
      (∀ k < C.count, slot ≤ (C.cell k).width) := by
  obtain ⟨transverse, hTransverse, bridges⟩ := FixedRunParking.exists_unaryParkingConnectors hP movie
  refine ⟨transverse, hTransverse, ?_⟩
  intro minWidth slotNeed
  let need := max slotNeed (2 * (minWidth + (M : ℕ)))
  obtain ⟨slot, hSlot, hNeed, hSlotPeriod, clocks⟩ := exists_uniformUnaryParkingChronology M need
  refine ⟨slot, hSlot, (le_max_left _ _).trans hNeed, hSlotPeriod, ?_⟩
  intro ι κ ν _ mesh phase A I J O side gap margin L key source hKey W arrival slack upper
    hPositive hSlots hWPeriod hArrival hPhase hWidth hSlack hEnds hNest hNonempty hTrans hClear
  let pulled := L.pullbackKeys (Finset.univ : Finset ν) key (fun q _ => hKey q)
  let R := pulled.toParking_of_disjoint_sources slack upper source hWidth hSlack
    (fun p _ => hNest p) (fun p _ j hj => (hTrans p j hj).2) (fun p _ => hNonempty p)
    (fun p _ q _ => hClear q (key p) (hKey p) (source p).normal)
  have hFit : ((Fintype.card ν * slot : ℕ) : ℤ) ≤ W.upper - W.lower :=
    (Int.ofNat_le.mpr hSlots).trans_eq W.width_cast
  have hPeriod : W.upper ≡ W.lower [ZMOD (M : ℤ)] := by
    have h := Int.natCast_dvd_natCast.mpr hWPeriod
    rw [W.width_cast] at h
    exact (Int.modEq_iff_dvd.mpr h).symm
  obtain ⟨C, hC, hSlotsWidths, _⟩ := clocks (Fintype.card ν) W.lower W.upper (Or.inl hPositive) hFit hPeriod
  have hCount : C.count = (Finset.univ : Finset ν).card := hC.trans Finset.card_univ.symm
  have hSol := bridges M hM R C hCount arrival minWidth (fun p _ => hEnds p) hArrival hPhase
    (fun k hk => ((le_max_right _ _).trans hNeed).trans (hSlotsWidths k hk))
    (fun p _ j hj => (hTrans p j hj).1)
  refine ⟨R, C, hCount, hSol, ?_, fun _ => rfl, hSlotsWidths⟩
  intro p
  exact (pulled.sourceShift_geometry slack upper source hWidth (fun q _ => hNest q)
    (fun q _ j hj => (hTrans q j hj).2) p (Finset.mem_univ _)).1

theorem exists_uniform_timedBatchParking_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ V ∈ P, ∀ j, (V j : ℕ) ∣ (M : ℕ)) (minWidth slotNeed : ℕ) :
    ∃ transverse slot : ℕ, 0 < transverse ∧ 0 < slot ∧ slotNeed ≤ slot ∧ (M : ℕ) ∣ slot ∧
    ∀ {ι κ ν : Type} [Fintype ν] {mesh : ℕ+} {phase : Site 3} {A : HalfOpenLatticeBox 3}
      {I : Finset ι} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
      (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)
      (key : ν ↪ ι) (source : ν → PeriodicMovieClip M movie) (hKey : ∀ p, key p ∈ I)
      (W : EventInterval) (arrival : ℤ) (slack upper : ℕ),
    0 < Fintype.card ν → Fintype.card ν * slot ≤ W.width → (M : ℕ) ∣ W.width →
    W.upper ≤ arrival → W.upper ≡ arrival [ZMOD (M : ℤ)] →
    upper + (M : ℕ) + 2 * slack ≤ side → gap ≤ slack →
    (∀ p, (source p).start + ((source p).width : ℤ) ≤ W.lower ∧
      (source p).start + ((source p).width : ℤ) ≡ W.lower [ZMOD (M : ℤ)]) →
    (∀ p, (source p).footprint.IsNestedIn A) →
    (∀ p j, (source p).footprint.lower j < (source p).footprint.upper j) →
    (∀ p j, j ≠ (source p).normal →
      (transverse : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j ∧
      (source p).footprint.upper j - (source p).footprint.lower j ≤ (upper : ℤ)) →
    (∀ p q, q ∈ I → ∀ n, Disjoint (L.box (q, n)).finsetCells (source p).footprint.finsetCells) →
    ∃ R : FixedRunParking M movie A (Finset.univ : Finset ν) source J O gap margin,
    ∃ C : LiteralMovieChronology W.lower W.upper M, ∃ hCount : C.count = (Finset.univ : Finset ν).card,
    Nonempty (FixedRunParking.UnaryParkingConnectors (P := P) R C hCount arrival minWidth) ∧
      (∀ p, (R.parked p).footprint.IsNestedIn (L.box (key p, (source p).normal))) ∧
      (∀ p, R.shift p = (L.pullbackKeys Finset.univ key (fun q _ => hKey q)).sourceShift slack source p) ∧
      (∀ k < C.count, slot ≤ (C.cell k).width) := by
  obtain ⟨transverse, hTransverse, plan⟩ := exists_uniform_timedBatchParking_earlyTransverse_four hP M movie hM
  obtain ⟨slot, hSlot, hSlotNeed, hPeriod, plan⟩ := plan minWidth slotNeed
  exact ⟨transverse, slot, hTransverse, hSlot, hSlotNeed, hPeriod, plan⟩

end ContinuousRectangleTilings.PreselectedTransverseLanes
