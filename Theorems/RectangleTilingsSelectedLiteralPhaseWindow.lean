import Theorems.RectangleTilingsPhaseGroupedActiveSources
import Theorems.RectangleTilingsPhaseCapWrapperCharge

/-! Select the literal normal window for a collector slot. A terminal that
retains its original endpoint margins lies in the central slab, including
when it meets an outer wall in its own normal direction. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

structure SelectedLiteralPhaseWindow {M : ℕ+} (A : HalfOpenLatticeBox 3)
    (r : CollectorPhaseGroup M) (pad : ℕ) where
  start : ℤ
  n : ℕ
  startInside : A.lower r.1 ≤ start
  finishInside : start + ((n * (M : ℕ) : ℕ) : ℤ) ≤ A.upper r.1
  nonzero : 0 < n
  startPhase : start ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)]
  finishPhase : start + ((n * (M : ℕ) : ℕ) : ℤ) ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)]
  lowerAtWall : if A.lower r.1 ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)] then start = A.lower r.1
    else (pad : ℤ) ≤ start - A.lower r.1
  upperAtWall : if A.upper r.1 ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)] then
    start + ((n * (M : ℕ) : ℕ) : ℤ) = A.upper r.1
    else (pad : ℤ) ≤ A.upper r.1 - (start + ((n * (M : ℕ) : ℕ) : ℤ))
  lowerDepth : start - A.lower r.1 < ((pad + (M : ℕ) : ℕ) : ℤ)
  upperDepth : A.upper r.1 - (start + ((n * (M : ℕ) : ℕ) : ℤ)) < ((pad + (M : ℕ) : ℕ) : ℤ)
  retains : ∀ {movie : Fin 4} (time : ℤ) (height : ℕ) (X : PeriodicMovieClip M movie),
    X.phaseGroup = r → X.NormalWallMargins (extrudedBox movie time height A) (pad + (M : ℕ)) →
    start ≤ X.normalStart ∧ X.normalStart + (X.normalLength : ℤ) ≤ start + ((n * (M : ℕ) : ℕ) : ℤ)

namespace SelectedLiteralPhaseWindow

variable {M : ℕ+} {A : HalfOpenLatticeBox 3} {r : CollectorPhaseGroup M} {pad : ℕ}

/-- The end of the actual catalogue of period-long normal blocks. -/
def finish (W : SelectedLiteralPhaseWindow A r pad) : ℤ :=
  W.start + ((W.n * (M : ℕ) : ℕ) : ℤ)

theorem ordered (W : SelectedLiteralPhaseWindow A r pad) : W.start ≤ W.finish := by
  unfold finish
  omega

theorem exists_of_room (A : HalfOpenLatticeBox 3) (r : CollectorPhaseGroup M) (pad : ℕ)
    (hRoom : 2 * ((pad : ℤ) + (M : ℤ)) < A.upper r.1 - A.lower r.1) :
    Nonempty (SelectedLiteralPhaseWindow A r pad) := by
  obtain ⟨lo, hi, n, hlo, hhi, hn, hLen, hStart, hFinish, hAtL, hAtU, hL, hU, fit⟩ :=
    exists_phaseTransportWindow M pad (r.2.val : ℤ) (A.lower r.1) (A.upper r.1) hRoom
  subst hi
  refine ⟨⟨lo, n, hlo, hhi, hn, hStart, hFinish, hAtL, hAtU, ?_, ?_, ?_⟩⟩
  · simpa only [Nat.cast_add] using hL
  · simpa only [Nat.cast_add] using hU
  · intro m t h X hGroup hWall
    have hSide := (X.phaseGroup_eq_iff r).mp hGroup
    have hAxis : X.normal = r.1 := Fin.succAbove_right_injective hSide.1
    have hStop : X.normalStart + (X.normalLength : ℤ) ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)] := by
      have hD : (M : ℤ) ∣ (X.normalLength : ℤ) := Int.natCast_dvd_natCast.mpr X.normalLength_dvd
      simpa only [add_zero] using hSide.2.add (Int.modEq_zero_iff_dvd.mpr hD)
    unfold PeriodicMovieClip.NormalWallMargins at hWall
    simp only [PeriodicMovieClip.axis, extrudedBox_transverse_lower, extrudedBox_transverse_upper, hAxis,
      Nat.cast_add] at hWall
    exact fit X.normalStart (X.normalStart + (X.normalLength : ℤ)) hSide.2 hStop hWall.1 hWall.2

theorem terminalFilter_eq (W : SelectedLiteralPhaseWindow A r pad) {ι : Type} {movie : Fin 4}
    (S : Finset ι) (X : ι → PeriodicMovieClip M movie) :
    S.filter (fun p => (X p).axis = movie.succAbove r.1 ∧ (X p).normalStart ≡ W.start [ZMOD (M : ℤ)]) =
      S.filter (fun p => (X p).phaseGroup = r) := by
  ext p
  simp only [Finset.mem_filter, PeriodicMovieClip.phaseGroup_eq_iff]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => h.trans W.startPhase, fun h => h.trans W.startPhase.symm⟩

theorem terminal_fits (W : SelectedLiteralPhaseWindow A r pad) {ι : Type} {movie : Fin 4}
    (time : ℤ) (height : ℕ) (S : Finset ι) (X : ι → PeriodicMovieClip M movie)
    (middle padded : Finset (Site 3))
    (hRoom : ∀ p ∈ S, (X p).footprint.IsNestedIn A ∧ time ≤ (X p).start ∧
      (X p).start + ((X p).width : ℤ) ≤ time + (height : ℤ))
    (hWalls : ∀ p ∈ S, (X p).NormalWallMargins (extrudedBox movie time height A) (pad + (M : ℕ)))
    (hMiddle : ∀ p ∈ S, (X p).phaseGroup = r → Disjoint (X p).footprint.finsetCells middle)
    (hPadded : ∀ p ∈ S, (X p).phaseGroup = r → Disjoint (X p).footprint.finsetCells padded) :
    (S.filter (fun p => (X p).axis = movie.succAbove r.1 ∧ (X p).normalStart ≡ W.start [ZMOD (M : ℤ)])).biUnion
      (fun p => extrudedRegion movie (X p).start (X p).width (X p).footprint.finsetCells) ⊆
        extrudedRegion movie time height (A.finsetCells \ ((phaseCapCells A r.1 W.start W.finish ∪ middle) ∪ padded)) := by
  rw [W.terminalFilter_eq S X]
  intro u hu
  obtain ⟨p, hp, hClip⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨hp, hGroup⟩ := Finset.mem_filter.mp hp
  obtain ⟨hNest, hStart, hEnd⟩ := hRoom p hp
  obtain ⟨hTimeLo, hTimeHi, hFoot⟩ := (mem_extrudedRegion _ _ _ _ u).mp hClip
  obtain ⟨hCutLo, hCutHi⟩ := W.retains time height (X p) hGroup (hWalls p hp)
  have hNormal : (X p).normal = r.1 := congrArg Prod.fst hGroup
  have hCut : (X p).normalStart + ((X p).normalLength : ℤ) = (X p).footprint.upper r.1 := by
    rw [(X p).normalLength_cast, add_sub_cancel, hNormal]
  rw [hCut] at hCutHi
  have hCenter : movie.removeNth u ∈ (A.axisSlab r.1 W.start W.finish).finsetCells := by
    apply ((A.axisSlab r.1 W.start W.finish).mem_finsetCells_iff _).mpr
    intro j
    have hA := (A.mem_finsetCells_iff _).mp (hNest.finsetCells_subset hFoot) j
    by_cases hj : j = r.1
    · subst j
      have hF := ((X p).footprint.mem_finsetCells_iff _).mp hFoot r.1
      have hLow : W.start ≤ (X p).footprint.lower r.1 := by
        simpa only [PeriodicMovieClip.normalStart, hNormal] using hCutLo
      simpa only [HalfOpenLatticeBox.axisSlab, Function.update_self] using
        (And.intro (hLow.trans hF.1) (hF.2.trans_le hCutHi))
    · simpa only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hA
  refine (mem_extrudedRegion _ _ _ _ u).mpr
    ⟨hStart.trans hTimeLo, hTimeHi.trans_le hEnd, Finset.mem_sdiff.mpr ⟨hNest.finsetCells_subset hFoot, ?_⟩⟩
  intro h
  rcases Finset.mem_union.mp h with hc | hpad
  · rcases Finset.mem_union.mp hc with hc | hmid
    · exact (Finset.disjoint_left.mp
        (phaseCaps_partition A r.1 W.start W.finish W.startInside W.ordered W.finishInside).1) hc hCenter
    · exact (Finset.disjoint_left.mp (hMiddle p hp hGroup)) hFoot hmid
  · exact (Finset.disjoint_left.mp (hPadded p hp hGroup)) hFoot hpad

end SelectedLiteralPhaseWindow
end ContinuousRectangleTilings
