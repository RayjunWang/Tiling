import Theorems.RectangleTilingsOrientedParkedArrivals
import Theorems.RectangleTilingsParkedStreamGapJoin
import Theorems.RectangleTilingsTerminalStreamCharge

/-! Virtual outside complements provide a boundary-retaining positive
interior bridge. Only the part inside the real window is used. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}

def boundaryRetainingGap (C : PeriodicMovieClip M movie) (W : EventInterval)
    (forward : Bool) (height terminalWidth : ℕ) : Finset (Site 4) :=
  extrudedRegion movie
    (if forward then W.lower + (C.width : ℤ)
      else W.upper - (height : ℤ) - (terminalWidth : ℤ))
    (height - C.width + terminalWidth) C.footprint.finsetCells

theorem exists_uniform_positive_boundaryRetainingGap {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ minimum : ℕ, 0 < minimum ∧
      ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
        (C : PeriodicMovieClip M movie) (W : EventInterval) (forward : Bool)
        (height terminalWidth : ℕ),
      C.width ≤ height → (M : ℕ) ∣ height → Nat.ModEq (M : ℕ) C.width terminalWidth →
      (∀ j ≠ C.normal, (minimum : ℤ) ≤ C.footprint.upper j - C.footprint.lower j) →
      FiniteRegionTiling P (C.boundaryRetainingGap W forward height terminalWidth) := by
  obtain ⟨minimum, hMin, fill⟩ := hP.exists_parkedStreamGapJoin_four movie
  refine ⟨minimum, hMin, ?_⟩
  intro M hM C W forward height terminalWidth hFit hHeight hPhase hWidths
  have hForward (start : ℤ) : FiniteRegionTiling P
      (extrudedRegion movie (start + (C.width : ℤ)) (height - C.width + terminalWidth) C.footprint.finsetCells) := by
    have h := fill (M : ℕ) hM ({()} : Finset Unit) (fun _ => C.axis) (fun _ => C.footprint)
      (fun _ _ => Fin.succAbove_ne _ _) (fun _ _ => C.ordered)
      (fun _ _ j hj => hWidths j (fun he => hj (congrArg movie.succAbove he)))
      (fun _ _ j hj => by
        have he : j = C.normal := Fin.succAbove_right_injective hj
        simpa only [he] using C.periodic)
      (by intro p hp q hq hpq; have he : p = q := Subsingleton.elim _ _; exact (hpq he).elim)
      start height 0 (fun _ => C.width) (fun _ => terminalWidth) hHeight (dvd_zero _)
      (fun _ _ => ⟨hFit, hPhase⟩)
    have hZero : extrudedRegion movie (start + (height : ℤ)) 0 C.footprint.finsetCells = ∅ := by
      ext u
      simp only [mem_extrudedRegion, Nat.cast_zero, add_zero, Finset.notMem_empty, iff_false]
      omega
    simp only [Finset.singleton_biUnion, hZero, Finset.union_empty, add_zero] at h
    have hCut : start + (C.width : ℤ) + ((height - C.width : ℕ) : ℤ) = start + (height : ℤ) := by
      rw [Nat.cast_sub hFit]
      ring
    have hJoin := (extrudedRegion_append movie C.footprint.finsetCells
      (start + (C.width : ℤ)) (height - C.width) terminalWidth).2
    rw [hCut] at hJoin
    exact hJoin ▸ h
  cases forward
  · have h := (hForward (-W.upper)).reflect movie 0
    rw [reflectRegion_movie_extruded] at h
    change FiniteRegionTiling P (extrudedRegion movie
      (0 - (-W.upper + (C.width : ℤ) + ((height - C.width + terminalWidth : ℕ) : ℤ)))
      (height - C.width + terminalWidth) C.footprint.finsetCells) at h
    have he : 0 - (-W.upper + (C.width : ℤ) + ((height - C.width + terminalWidth : ℕ) : ℤ)) =
        W.upper - (height : ℤ) - (terminalWidth : ℤ) := by
      rw [Nat.cast_add, Nat.cast_sub hFit]
      ring
    simpa only [boundaryRetainingGap, Bool.false_eq_true, if_false, he] using h
  · exact hForward W.lower

end PeriodicMovieClip

theorem TwoAxisCondition.exists_uniform_boundaryRetainingBridge {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ minimum : ℕ, 0 < minimum ∧
      ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
        (C : PeriodicMovieClip M movie) (W : EventInterval) (forward : Bool)
        (height terminalMin : ℕ),
      (if forward then C.start = W.lower else C.start + (C.width : ℤ) = W.upper) →
      C.width ≤ height → (M : ℕ) ∣ height → height + (terminalMin + (M : ℕ)) ≤ W.width →
      (∀ j ≠ C.normal, (minimum : ℤ) ≤ C.footprint.upper j - C.footprint.lower j) →
      ∃ (auxiliaryWidth terminalWidth : ℕ) (X : StraightMovieBridge M movie),
        terminalMin ≤ auxiliaryWidth ∧ auxiliaryWidth < terminalMin + (M : ℕ) ∧
        terminalMin ≤ terminalWidth ∧ terminalWidth < terminalMin + (M : ℕ) ∧
        (M : ℕ) ∣ C.width + auxiliaryWidth ∧ (M : ℕ) ∣ auxiliaryWidth + terminalWidth ∧
        Nat.ModEq (M : ℕ) C.width terminalWidth ∧
        (if forward then X.cut = W.lower ∧ X.arrival = W.lower + (height : ℤ)
          else X.cut = W.upper - (height : ℤ) ∧ X.arrival = W.upper) ∧
        (StraightMovieBridge.orientedSource forward X).width = auxiliaryWidth ∧
        (StraightMovieBridge.orientedCollector forward X) =
          C.atFace (if forward then W.lower + (height : ℤ)
            else W.upper - (height : ℤ) - (terminalWidth : ℤ)) terminalWidth ∧
        X.cells.filter (fun u => W.lower ≤ u movie ∧ u movie < W.upper) =
          C.movieCells ∪ C.boundaryRetainingGap W forward height terminalWidth ∧
        Disjoint C.movieCells (C.boundaryRetainingGap W forward height terminalWidth) ∧
        FiniteRegionTiling P (C.boundaryRetainingGap W forward height terminalWidth) ∧
        finiteRegionCharge P (StraightMovieBridge.orientedCollector forward X).movieCells =
          finiteRegionCharge P C.movieCells := by
  obtain ⟨minimum, hMin, fill⟩ := PeriodicMovieClip.exists_uniform_positive_boundaryRetainingGap hP movie
  refine ⟨minimum, hMin, ?_⟩
  intro M hM C W forward height terminalMin hFace hFit hPeriod hRoom hWidths
  obtain ⟨a, t, haL, haU, htL, htU, hA, hT, hPhase⟩ := exists_two_stream_complements M C.width terminalMin
  have hPositive := fill M hM C W forward height t hFit hPeriod hPhase hWidths
  have hCast : (height : ℤ) + (t : ℤ) ≤ W.upper - W.lower := by
    have hr : height + t ≤ W.width := by omega
    have hw := W.width_cast
    have hc := Int.ofNat_le.mpr hr
    push_cast at hc
    omega
  have hLen : ((height - C.width + t : ℕ) : ℤ) = (height : ℤ) - (C.width : ℤ) + (t : ℤ) := by
    rw [Nat.cast_add, Nat.cast_sub hFit]
  have hHeightPhase (face : ℤ) : face ≡ face + (height : ℤ) [ZMOD (M : ℤ)] := by
    exact Int.modEq_iff_dvd.mpr (by simpa only [add_sub_cancel_left] using Int.natCast_dvd_natCast.mpr hPeriod)
  cases forward
  · simp only [Bool.false_eq_true, if_false] at hFace
    let terminal := C.atFace (W.upper - (height : ℤ) - (t : ℤ)) t
    have hCut : terminal.start + (terminal.width : ℤ) = W.upper - (height : ℤ) := by
      change W.upper - (height : ℤ) - (t : ℤ) + (t : ℤ) = _
      ring
    let X : StraightMovieBridge M movie :=
      ⟨terminal, W.upper, a, by rw [hCut]; omega,
        by rw [hCut]; simpa only [sub_add_cancel] using hHeightPhase (W.upper - (height : ℤ)),
        by simpa only [terminal, PeriodicMovieClip.atFace, add_comm] using hT⟩
    let Y : StraightMovieBridge M movie :=
      ⟨C, W.upper, a, hFace.le, hFace.symm ▸ Int.ModEq.refl W.upper, hA⟩
    have hAux : X.incoming = Y.incoming := rfl
    have hChargeX := X.endpoint_charges_zero hP hM
    have hChargeY := Y.endpoint_charges_zero hP hM
    rw [hAux] at hChargeX
    have hCharge : finiteRegionCharge P X.outgoing.movieCells = finiteRegionCharge P C.movieCells := by
      exact add_right_cancel (hChargeX.trans hChargeY.symm)
    refine ⟨a, t, X, haL, haU, htL, htU, hA, hT, hPhase, ⟨hCut, rfl⟩, rfl, rfl, ?_, ?_, hPositive, hCharge⟩
    · ext u
      simp only [Finset.mem_filter, StraightMovieBridge.movieCells_mem, X, terminal,
        PeriodicMovieClip.movieCells, PeriodicMovieClip.atFace, PeriodicMovieClip.boundaryRetainingGap,
        Bool.false_eq_true, if_false, Finset.mem_union, mem_extrudedRegion, hLen]
      constructor
      · rintro ⟨⟨hl, hu, hs⟩, hwl, hwu⟩
        by_cases h : u movie < C.start
        · exact Or.inr ⟨hl, by omega, hs⟩
        · exact Or.inl ⟨by omega, by omega, hs⟩
      · rintro (⟨hl, hu, hs⟩ | ⟨hl, hu, hs⟩) <;> exact ⟨⟨by omega, by omega, hs⟩, by omega, by omega⟩
    · apply Finset.disjoint_left.mpr
      intro u hu hv
      have hu := (mem_extrudedRegion _ _ _ _ _).mp hu
      have hv := (mem_extrudedRegion _ _ _ _ _).mp hv
      change W.upper - (height : ℤ) - (t : ℤ) ≤ u movie ∧
        u movie < W.upper - (height : ℤ) - (t : ℤ) + ((height - C.width + t : ℕ) : ℤ) ∧ _ at hv
      rw [hLen] at hv
      omega
  · simp only [if_true] at hFace
    let auxiliary := C.atFace (W.lower - (a : ℤ)) a
    have hCut : auxiliary.start + (auxiliary.width : ℤ) = W.lower := by
      change W.lower - (a : ℤ) + (a : ℤ) = _
      ring
    let X : StraightMovieBridge M movie :=
      ⟨auxiliary, W.lower + (height : ℤ), t, by rw [hCut]; omega,
        hCut.symm ▸ hHeightPhase W.lower, hT⟩
    let Y : StraightMovieBridge M movie :=
      ⟨auxiliary, W.lower, C.width, hCut.le, hCut.symm ▸ Int.ModEq.refl W.lower,
        by simpa only [auxiliary, PeriodicMovieClip.atFace, add_comm] using hA⟩
    have hBoundary : Y.incoming = C := by
      change { C with start := W.lower, width := C.width } = C
      rw [← hFace]
    have hChargeX := X.endpoint_charges_zero hP hM
    have hChargeY := Y.endpoint_charges_zero hP hM
    rw [hBoundary] at hChargeY
    have hCharge : finiteRegionCharge P X.incoming.movieCells = finiteRegionCharge P C.movieCells := by
      exact add_left_cancel (hChargeX.trans hChargeY.symm)
    refine ⟨a, t, X, haL, haU, htL, htU, hA, hT, hPhase, ⟨hCut, rfl⟩, rfl, rfl, ?_, ?_, hPositive, hCharge⟩
    · ext u
      simp only [Finset.mem_filter, StraightMovieBridge.movieCells_mem, X, auxiliary,
        PeriodicMovieClip.movieCells, PeriodicMovieClip.atFace, PeriodicMovieClip.boundaryRetainingGap,
        if_true, Finset.mem_union, mem_extrudedRegion, hLen]
      constructor
      · rintro ⟨⟨hl, hu, hs⟩, hwl, hwu⟩
        by_cases h : u movie < C.start + (C.width : ℤ)
        · exact Or.inl ⟨by omega, h, hs⟩
        · exact Or.inr ⟨by omega, by omega, hs⟩
      · rintro (⟨hl, hu, hs⟩ | ⟨hl, hu, hs⟩) <;> exact ⟨⟨by omega, by omega, hs⟩, by omega, by omega⟩
    · apply Finset.disjoint_left.mpr
      intro u hu hv
      have hu := (mem_extrudedRegion _ _ _ _ _).mp hu
      have hv := (mem_extrudedRegion _ _ _ _ _).mp hv
      change W.lower + (C.width : ℤ) ≤ u movie ∧ _ at hv
      omega

end ContinuousRectangleTilings
