import Theorems.RectangleTilingsOrientedRecodingClips

/-! Join a complete source clip to the complementary inside-window
input. Neither orientation truncates the original source. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ContinuousRectangleTilings.PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}

theorem exists_recodingSourceJoin (C : PeriodicMovieClip M movie) (W : EventInterval)
    (forward : Bool) (before : ℕ)
    (hFace : if forward then C.start + (C.width : ℤ) = W.lower else C.start = W.upper)
    (hDiv : (M : ℕ) ∣ C.width + before) :
    ∃ X : StraightMovieBridge M movie,
      X.cells = C.movieCells ∪ (C.recodingInput W forward before).movieCells ∧
      X.outgoing.footprint = C.footprint ∧ X.outgoing.normal = C.normal ∧
      (if forward then X.outgoing = C ∧ X.incoming = C.recodingInput W forward before
        else X.incoming = C ∧ X.outgoing = C.recodingInput W forward before) := by
  cases forward
  · change C.start = W.upper at hFace
    let input := C.recodingInput W false before
    have hCut : input.start + (input.width : ℤ) = C.start := by
      change W.upper - (before : ℤ) + (before : ℤ) = C.start
      omega
    let X : StraightMovieBridge M movie :=
      ⟨input, C.start, C.width, hCut.le, hCut ▸ Int.ModEq.refl _,
        by simpa only [input, recodingInput, atFace, Nat.add_comm] using hDiv⟩
    have hIncoming : X.incoming = C := by
      change { C with start := C.start, width := C.width } = C
      rfl
    have hMiddle : X.middle = ∅ := by
      have hGap : X.gap = 0 := by
        change (C.start - (input.start + (input.width : ℤ))).toNat = 0
        rw [hCut, sub_self]
        rfl
      rw [StraightMovieBridge.middle, hGap]
      apply Finset.eq_empty_of_forall_notMem
      intro u hu
      obtain ⟨hl, hh, _⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
      simp only [Nat.cast_zero, add_zero] at hh
      omega
    refine ⟨X, ?_, rfl, rfl, hIncoming, rfl⟩
    change (input.movieCells ∪ X.middle) ∪ X.incoming.movieCells = _
    rw [hMiddle, Finset.union_empty, hIncoming, Finset.union_comm]
  · change C.start + (C.width : ℤ) = W.lower at hFace
    let X : StraightMovieBridge M movie :=
      ⟨C, W.lower, before, hFace.le, hFace ▸ Int.ModEq.refl _, hDiv⟩
    have hIncoming : X.incoming = C.recodingInput W true before := rfl
    have hMiddle : X.middle = ∅ := by
      have hGap : X.gap = 0 := by
        change (W.lower - (C.start + (C.width : ℤ))).toNat = 0
        rw [hFace, sub_self]
        rfl
      rw [StraightMovieBridge.middle, hGap]
      apply Finset.eq_empty_of_forall_notMem
      intro u hu
      obtain ⟨hl, hh, _⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
      simp only [Nat.cast_zero, add_zero] at hh
      omega
    refine ⟨X, ?_, rfl, rfl, rfl, hIncoming⟩
    change (C.movieCells ∪ X.middle) ∪ X.incoming.movieCells = _
    rw [hMiddle, Finset.union_empty, hIncoming]

theorem exists_uniform_positive_recodingSourceJoin {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ minimum : ℕ, 0 < minimum ∧
      ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
        (C : PeriodicMovieClip M movie) (W : EventInterval) (forward : Bool) (before : ℕ),
      (if forward then C.start + (C.width : ℤ) = W.lower else C.start = W.upper) →
      (M : ℕ) ∣ C.width + before →
      (∀ j ≠ C.normal, (minimum : ℤ) ≤ C.footprint.upper j - C.footprint.lower j) →
      FiniteRegionTiling P (C.movieCells ∪ (C.recodingInput W forward before).movieCells) := by
  obtain ⟨minimum, hMin, fill⟩ := StraightMovieBridge.exists_uniform_positive hP movie
  refine ⟨minimum, hMin, ?_⟩
  intro M hM C W forward before hFace hDiv hWidths
  obtain ⟨X, hExact, hFootprint, hNormal, _⟩ := C.exists_recodingSourceJoin W forward before hFace hDiv
  rw [← hExact]
  exact fill M hM X (by simpa only [hFootprint, hNormal] using hWidths)

end ContinuousRectangleTilings.PeriodicMovieClip
