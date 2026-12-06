import Theorems.RectangleTilingsActualPreparedStandaloneCap

/-! Read the neutral cap obstacles from the actual fixed bank, event
envelopes, and upper endpoint room. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray ScheduledMovieRealization
open scoped Classical

structure NeutralCapBoxGeometry (M : ℕ+) (base X : HalfOpenLatticeBox 3) (reach minimumWidth : ℕ) where
  nested : X.IsNestedIn base
  minimum : ∀ j, (minimumWidth : ℤ) ≤ X.upper j - X.lower j
  wall : ∀ j, X.NormalWallMargins base j reach
  periodic_short : ∃ i j, i ≠ j ∧
    (M : ℤ) ∣ X.upper i - X.lower i ∧ (M : ℤ) ∣ X.upper j - X.lower j ∧
      X.upper i - X.lower i + 2 * (reach : ℤ) < base.upper i - base.lower i ∧
      X.upper j - X.lower j + 2 * (reach : ℤ) < base.upper j - base.lower j

namespace NeutralCapBoxGeometry

variable {M : ℕ+} {base X : HalfOpenLatticeBox 3} {reach minimumWidth : ℕ}
  (G : NeutralCapBoxGeometry M base X reach minimumWidth)

include G

theorem positive (hMinimum : 0 < minimumWidth) (j : Fin 3) : X.lower j < X.upper j :=
  sub_pos.mp ((Int.natCast_pos.mpr hMinimum).trans_le (G.minimum j))

theorem period_charge : finiteRegionCharge (periodPalette M) X.finsetCells = 0 := by
  obtain ⟨i, _, _, hPeriod, _, _, _⟩ := G.periodic_short
  exact (periodPalette_twoAxisCondition M).finiteRegionCharge_periodicSide_three M (periodPalette_side_dvd M) X
    (fun j => (G.nested j).2.1) i hPeriod

theorem nonspanning : ProjectedRodExterior.NonspanningTwo base X := by
  obtain ⟨i, j, hij, _, _, hi, hj⟩ := G.periodic_short
  have exists_gap (k : Fin 3) (h : X.upper k - X.lower k + 2 * (reach : ℤ) < base.upper k - base.lower k) :
      base.lower k < X.lower k ∨ X.upper k < base.upper k := by
    have hn := G.nested k
    have hp : (0 : ℤ) ≤ reach := Int.natCast_nonneg _
    omega
  exact ⟨i, j, hij, exists_gap i hi, exists_gap j hj⟩

end NeutralCapBoxGeometry

namespace ActualDirectionalMoviePlan.Prepared

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)

abbrev wideMacroSide := ((L.D.sizing R K).bankCount U.early K + 1) *
  (L.machine.spatial.bankSide + (L.bankMesh : ℕ) * L.machine.spatial.bankGap)

abbrev wideMacro (n : Fin 3) := V.macroBank.box ((), n)

abbrev wideEventEnvelope (event : Fin (ActualOutsideMovieScalars.eventSlots K)) (r : Fin (M : ℕ)) :=
  V.grid.eventRoomEnvelope event true L.cap.eventPadding r

abbrev wideCapRoom := V.grid.room (upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top)

structure NeutralWideCapGeometry (event : Fin (ActualOutsideMovieScalars.eventSlots K)) (reach gap minimumWidth : ℕ) where
  macro_box : ∀ n, NeutralCapBoxGeometry M (projectedLatticeBox A movie) (V.wideMacro n) reach minimumWidth
  macro_normal : ∀ n, (V.wideMacro n).lower n = (projectedLatticeBox A movie).lower n ∧
    (V.wideMacro n).upper n = (projectedLatticeBox A movie).upper n
  macro_period : ∀ n j, j ≠ n → (M : ℤ) ∣ (V.wideMacro n).upper j - (V.wideMacro n).lower j
  macro_pair : Pairwise fun n j => (V.wideMacro n).SeparatedBy (V.wideMacro j) (gap : ℤ)
  event_box : ∀ r, NeutralCapBoxGeometry M (projectedLatticeBox A movie) (V.wideEventEnvelope event r) reach minimumWidth
  event_nested : ∀ r, (V.wideEventEnvelope event r).IsNestedIn V.grid.machine
  event_period : ∀ r j, (M : ℤ) ∣ (V.wideEventEnvelope event r).upper j - (V.wideEventEnvelope event r).lower j
  event_pair : Pairwise fun r s => (V.wideEventEnvelope event r).SeparatedBy (V.wideEventEnvelope event s) (gap : ℤ)
  cap_room : NeutralCapBoxGeometry M (projectedLatticeBox A movie) V.wideCapRoom reach minimumWidth
  cap_period : ∀ j, (M : ℤ) ∣ V.wideCapRoom.upper j - V.wideCapRoom.lower j
  cap_event : ∀ r, V.wideCapRoom.SeparatedBy (V.wideEventEnvelope event r) (gap : ℤ)
  macro_event : ∀ n r, (V.wideMacro n).SeparatedBy (V.wideEventEnvelope event r) (gap : ℤ)
  macro_cap : ∀ n, (V.wideMacro n).SeparatedBy V.wideCapRoom (gap : ℤ)

theorem neutralWideCapGeometry (event : Fin (ActualOutsideMovieScalars.eventSlots K)) (reach gap minimumWidth : ℕ)
    (hBankMargin : reach + 1 ≤ L.machine.spatial.bankMargin)
    (hOuterMargin : reach + 1 ≤ L.machine.spatial.outerMargin)
    (hBankGap : gap ≤ L.machine.spatial.bankGap)
    (hRoomGap : gap + 2 * L.cap.eventPadding ≤ L.rooms.roomMarginNeed L.machine.arrayGap)
    (hMacroWidth : minimumWidth ≤ wideMacroSide (L := L))
    (hRoomWidth : minimumWidth ≤ L.machine.side)
    (hAmbient : ∀ j, (minimumWidth : ℤ) ≤ (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j) :
    V.NeutralWideCapGeometry event reach gap minimumWidth := by
  let base := projectedLatticeBox A movie
  let topTag := upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top
  have hBank (n : Fin 3) := V.macroBank.nested ((), n) (Finset.mem_univ ())
  have hNormal (n : Fin 3) : (V.wideMacro n).lower n = base.lower n ∧ (V.wideMacro n).upper n = base.upper n :=
    ⟨V.macroBank.normal_lower ((), n) (Finset.mem_univ ()), V.macroBank.normal_upper ((), n) (Finset.mem_univ ())⟩
  have hBankPer (n j : Fin 3) (hj : j ≠ n) : (M : ℤ) ∣ (V.wideMacro n).upper j - (V.wideMacro n).lower j := by
    have h := V.macroBank.transverse_phase ((), n) (Finset.mem_univ ()) j hj
    exact (Int.natCast_dvd_natCast.mpr (L.ordinary.hMeshM.trans L.bank_period_ordinary)).trans
      (Int.modEq_iff_dvd.mp (h.1.trans h.2.symm))
  have hBankTrans (n j : Fin 3) (hj : j ≠ n) :
      base.lower j + (L.machine.spatial.bankMargin : ℤ) ≤ (V.wideMacro n).lower j ∧
      (V.wideMacro n).upper j + (L.machine.spatial.bankMargin : ℤ) ≤ base.upper j :=
    V.macroBank.transverse_margin ((), n) (Finset.mem_univ ()) j hj
  have hBankStrict (n j : Fin 3) (hj : j ≠ n) : (V.wideMacro n).upper j - (V.wideMacro n).lower j + 2 * (reach : ℤ) < base.upper j - base.lower j := by
    have h := hBankTrans n j hj
    have hm := Int.ofNat_le.mpr hBankMargin
    push_cast at hm
    omega
  have hMacro (n : Fin 3) : NeutralCapBoxGeometry M base (V.wideMacro n) reach minimumWidth := by
    refine ⟨hBank n, ?_, ?_, ?_⟩
    · intro j
      by_cases he : j = n
      · subst j
        rw [(hNormal n).1, (hNormal n).2]
        exact hAmbient n
      · rw [V.macroBank.transverse_width ((), n) (Finset.mem_univ ()) j he]
        exact Int.ofNat_le.mpr hMacroWidth
    · intro j
      by_cases he : j = n
      · subst j
        exact ⟨Or.inl (hNormal n).1, Or.inl (hNormal n).2⟩
      · obtain ⟨ha, hb⟩ := hBankTrans n j he
        have hm : (reach : ℤ) ≤ L.machine.spatial.bankMargin := Int.ofNat_le.mpr ((Nat.le_succ _).trans hBankMargin)
        exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
    · let i := n.succAbove (0 : Fin 2)
      let j := n.succAbove (1 : Fin 2)
      have hi : i ≠ n := Fin.succAbove_ne _ _
      have hj : j ≠ n := Fin.succAbove_ne _ _
      exact ⟨i, j, (fun h => (by decide : (0 : Fin 2) ≠ 1) (Fin.succAbove_right_injective h)),
        hBankPer n i hi, hBankPer n j hj, hBankStrict n i hi, hBankStrict n j hj⟩
  obtain ⟨hEventNest, hEventWidth, hEventPair, hRoomEvent⟩ := V.grid.eventRoomEnvelope_geometry event true L.cap.eventPadding gap hRoomGap
  have hEventPeriod (r : Fin (M : ℕ)) (j : Fin 3) :
      (M : ℤ) ∣ (V.wideEventEnvelope event r).upper j - (V.wideEventEnvelope event r).lower j := by
    rw [hEventWidth r j]
    exact Int.natCast_dvd_natCast.mpr (dvd_add L.machine.sidePeriod (L.capPaddingPeriod.trans (dvd_mul_left _ _)))
  have hTopPeriod (j : Fin 3) : (M : ℤ) ∣ V.wideCapRoom.upper j - V.wideCapRoom.lower j := by
    rw [V.grid.roomWidth topTag j]
    exact Int.natCast_dvd_natCast.mpr L.machine.sidePeriod
  have hInMachine (X : HalfOpenLatticeBox 3) (hX : X.IsNestedIn V.grid.machine)
      (hPer : ∀ j, (M : ℤ) ∣ X.upper j - X.lower j)
      (hWidth : ∀ j, (minimumWidth : ℤ) ≤ X.upper j - X.lower j) :
      NeutralCapBoxGeometry M base X reach minimumWidth := by
    have hMargin (j : Fin 3) : base.lower j + (L.machine.spatial.outerMargin : ℤ) ≤ X.lower j ∧
          X.upper j + (L.machine.spatial.outerMargin : ℤ) ≤ base.upper j := by
      have h := V.grid.wall j
      have hn := hX j
      dsimp only [base]
      exact ⟨by omega, by omega⟩
    have hm := Int.ofNat_le.mpr hOuterMargin
    push_cast at hm
    refine ⟨fun j => ⟨(V.grid.nested j).1.trans (hX j).1, (hX j).2.1, (hX j).2.2.trans (V.grid.nested j).2.2⟩,
      hWidth, ?_, ⟨0, 1, by decide, hPer 0, hPer 1, ?_, ?_⟩⟩
    · intro j
      obtain ⟨ha, hb⟩ := hMargin j
      exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
    · have h := hMargin 0
      omega
    · have h := hMargin 1
      omega
  have hEvent (r : Fin (M : ℕ)) : NeutralCapBoxGeometry M base (V.wideEventEnvelope event r) reach minimumWidth :=
    hInMachine _ (hEventNest r) (hEventPeriod r) (fun j => by
      rw [hEventWidth r j]
      exact Int.ofNat_le.mpr (hRoomWidth.trans (Nat.le_add_right _ _)))
  have hCap : NeutralCapBoxGeometry M base V.wideCapRoom reach minimumWidth :=
    hInMachine _ (V.grid.roomNested topTag) hTopPeriod (fun j => by
      rw [V.grid.roomWidth topTag j]
      exact Int.ofNat_le.mpr hRoomWidth)
  have hMacroMachine (n : Fin 3) : (V.wideMacro n).SeparatedBy V.grid.machine (gap : ℤ) := by
    have h := V.macroBank.clears_obstacles ((), n) (Finset.mem_univ ()) (.inr ())
      (Finset.inr_mem_disjSum.mpr (Finset.mem_singleton_self ()))
    exact h.lower_gap (Int.ofNat_le.mpr hBankGap)
  refine ⟨hMacro, hNormal, hBankPer, ?_, hEvent, hEventNest, hEventPeriod, hEventPair, hCap, hTopPeriod,
    hRoomEvent topTag (by simp [topTag, upperCapEndpointTag]), ?_, ?_⟩
  · intro n j hnj
    exact (V.macroBank.separated (Finset.mem_product.mpr ⟨Finset.mem_univ (), Finset.mem_univ n⟩)
      (Finset.mem_product.mpr ⟨Finset.mem_univ (), Finset.mem_univ j⟩) (fun h => hnj (congrArg Prod.snd h))).lower_gap
      (Int.ofNat_le.mpr hBankGap)
  · exact fun n r => ((hMacroMachine n).symm.mono_endpoints
      (fun j => ⟨(hEventNest r j).1, (hEventNest r j).2.2⟩)).symm
  · exact fun n => ((hMacroMachine n).symm.mono_endpoints
      (fun j => ⟨(V.grid.roomNested topTag j).1, (V.grid.roomNested topTag j).2.2⟩)).symm

end ActualDirectionalMoviePlan.Prepared
end ContinuousRectangleTilings
