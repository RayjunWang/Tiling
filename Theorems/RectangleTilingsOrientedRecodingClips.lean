import Theorems.RectangleTilingsRecodedStreamBridges
import Theorems.RectangleTilingsEventRecodingWindows

/-! Literal inside-window clips for both directions of a run recoder.
The original complete source clip remains outside the adjacent window. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ContinuousRectangleTilings.PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}

def recodingInput (C : PeriodicMovieClip M movie) (W : EventInterval) (forward : Bool)
    (width : ℕ) : PeriodicMovieClip M movie :=
  C.atFace (if forward then W.lower else W.upper - (width : ℤ)) width

def recodingOutput (C : PeriodicMovieClip M movie) (δ : Site 3) (W : EventInterval)
    (forward : Bool) (width : ℕ) : PeriodicMovieClip M movie :=
  (C.translateFootprint δ).atFace (if forward then W.upper - (width : ℤ) else W.lower) width

theorem recodingPair_normalSupport (C : PeriodicMovieClip M movie) (δ : Site 3)
    (hNormal : δ C.normal = 0) (W : EventInterval) (forward : Bool) (before after : ℕ) :
    (C.recodingInput W forward before).axis = C.axis ∧
      (C.recodingOutput δ W forward after).axis = C.axis ∧
      (C.recodingInput W forward before).normalStart = C.normalStart ∧
      (C.recodingOutput δ W forward after).normalStart = C.normalStart ∧
      (C.recodingInput W forward before).normalLength = C.normalLength ∧
      (C.recodingOutput δ W forward after).normalLength = C.normalLength :=
  ⟨rfl, rfl, rfl, C.translateFootprint_normalStart δ hNormal, rfl,
    C.translateFootprint_normalLength δ⟩

theorem recodingPair_time_geometry (C : PeriodicMovieClip M movie) (δ : Site 3)
    (W : EventInterval) (forward : Bool) (before after central : ℕ)
    (hRoom : before + after + central ≤ W.width) :
    let input := C.recodingInput W forward before
    let output := C.recodingOutput δ W forward after
    W.lower ≤ input.start ∧ input.start + (input.width : ℤ) ≤ W.upper ∧
      W.lower ≤ output.start ∧ output.start + (output.width : ℤ) ≤ W.upper ∧
      (if forward then input.start = W.lower ∧ output.start + (output.width : ℤ) = W.upper ∧
          input.start + (input.width : ℤ) + (central : ℤ) ≤ output.start
        else input.start + (input.width : ℤ) = W.upper ∧ output.start = W.lower ∧
          output.start + (output.width : ℤ) + (central : ℤ) ≤ input.start) := by
  have hCast : (before : ℤ) + (after : ℤ) + (central : ℤ) ≤ W.upper - W.lower := by
    rw [← W.width_cast]
    exact_mod_cast hRoom
  cases forward
  · dsimp only [recodingInput, recodingOutput, atFace, translateFootprint]
    simp only [Bool.false_eq_true, if_false]
    exact ⟨by omega, by omega, by omega, by omega, by omega, trivial, by omega⟩
  · dsimp only [recodingInput, recodingOutput, atFace, translateFootprint]
    simp only [if_true]
    exact ⟨by omega, by omega, by omega, by omega, trivial, by omega, by omega⟩

theorem exists_recodingPairWidths (C : PeriodicMovieClip M movie) (minimum : ℕ) :
    ∃ before after : ℕ,
      minimum ≤ before ∧ before < minimum + (M : ℕ) ∧
      minimum ≤ after ∧ after < minimum + (M : ℕ) ∧
      (M : ℕ) ∣ C.width + before ∧ (M : ℕ) ∣ before + after ∧
      Nat.ModEq (M : ℕ) C.width after ∧
      ∀ (central : ℕ) (W : EventInterval),
        2 * (minimum + (M : ℕ)) + central ≤ W.width → before + after + central ≤ W.width := by
  obtain ⟨before, after, hl, hh, hal, hah, hi, ho, hPhase⟩ :=
    exists_two_stream_complements M C.width minimum
  exact ⟨before, after, hl, hh, hal, hah, hi, ho, hPhase, fun central W h => by omega⟩

theorem recodingPair_subset_slab (C : PeriodicMovieClip M movie) (δ : Site 3)
    (W : EventInterval) (forward : Bool) (before after central : ℕ)
    (hRoom : before + after + central ≤ W.width) (base : Finset (Site 3))
    (hIn : C.footprint.finsetCells ⊆ base)
    (hOut : (C.translateFootprint δ).footprint.finsetCells ⊆ base) :
    (C.recodingInput W forward before).movieCells ∪ (C.recodingOutput δ W forward after).movieCells ⊆
      extrudedRegion movie W.lower W.width base := by
  obtain ⟨hil, hiu, hol, hou, _⟩ := C.recodingPair_time_geometry δ W forward before after central hRoom
  have hW := W.width_cast
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨hl, hu, hs⟩ := (mem_extrudedRegion _ _ _ _ _).mp hx
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hil.trans hl, by omega, hIn hs⟩
  · obtain ⟨hl, hu, hs⟩ := (mem_extrudedRegion _ _ _ _ _).mp hx
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hol.trans hl, by omega, hOut hs⟩

end ContinuousRectangleTilings.PeriodicMovieClip
