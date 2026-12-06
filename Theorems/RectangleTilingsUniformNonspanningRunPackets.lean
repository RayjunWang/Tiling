import Theorems.RectangleTilingsNonspanningOrientedRunPackets
import Theorems.RectangleTilingsUniformOrientedRunPackets

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section
namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_uniform_nonspanningRunPackets_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) → ∀ floor : ℕ,
    ∃ minimum buffer a K sideBound : ℕ,
      0 < minimum ∧ floor ≤ minimum ∧ 0 < buffer ∧ floor ≤ buffer ∧ floor ≤ a ∧ 0 < a ∧
    ∀ gapFloor : ℕ, ∃ padding : ℕ,
    ∀ guard : ℕ, ∃ baseMinimum : ℕ,
    ∀ (normal : TransverseMovieAxis movie) (basePadding margin bound clearance : ℕ),
      baseMinimum ≤ basePadding → basePadding + (M : ℕ) + margin ≤ clearance →
    ∀ (A B : HalfOpenLatticeBox 4),
      DirectionalHoleAdmissible A B movie M minimum bound clearance (.baseRun normal.val normal.property) →
      (∀ j, (bound : ℤ) < A.upper j - A.lower j) →
      2 * (minimum : ℤ) + (M : ℤ) ≤ A.upper normal.val - A.lower normal.val →
    ∀ (bottom top : ℕ) (band : EventInterval),
      A.lower movie + (bottom : ℤ) ≤ band.lower → band.upper ≤ A.upper movie - (top : ℤ) →
      (if B.lower movie = A.lower movie then band.lower = A.lower movie + (bottom : ℤ)
        else band.lower + (padding : ℤ) ≤ B.lower movie) →
      (if B.upper movie = A.upper movie then band.upper = A.upper movie - (top : ℤ)
        else B.upper movie + (padding : ℤ) ≤ band.upper) →
    ∀ forward : Bool, (if forward then B.upper movie ≠ A.upper movie else B.lower movie ≠ A.lower movie) →
      Nonempty (NonspanningOrientedRunPacket P A B movie normal.val M bottom top
        (bound + 2 * basePadding + (M : ℕ)) a (2 * K) band forward
        buffer gapFloor guard sideBound padding) := by
  classical
  let sample : TransverseMovieAxis movie := ⟨movie.succAbove 0, Fin.succAbove_ne _ _⟩
  have h (j : TransverseMovieAxis movie) := hP.exists_nonspanning_orientedRunPacket_four movie j.val j.property
  choose threshold hThreshold derive using h
  let choices : Finset (TransverseMovieAxis movie) := Finset.univ
  refine ⟨choices.sup threshold, (hThreshold sample).trans_le (Finset.le_sup (Finset.mem_univ sample)), ?_⟩
  intro M hM hThreshold floor
  have hGate (j : TransverseMovieAxis movie) : threshold j ≤ (M : ℕ) :=
    (Finset.le_sup (f := threshold) (Finset.mem_univ j)).trans hThreshold
  choose g side count width hg hFloorG hFloorA ha build using fun j => derive j M hM (hGate j) floor
  let minimum := choices.sup g
  let K := choices.sup count
  let sideBound := choices.sup width
  let sizes := choices.image side
  let buffers := choices.image g
  have hSizes : sizes.Nonempty := ⟨side sample, Finset.mem_image_of_mem side (Finset.mem_univ sample)⟩
  have hBuffers : buffers.Nonempty := ⟨g sample, Finset.mem_image_of_mem g (Finset.mem_univ sample)⟩
  let a := sizes.min' hSizes
  let buffer := buffers.min' hBuffers
  have hMin (j : TransverseMovieAxis movie) : g j ≤ minimum := Finset.le_sup (Finset.mem_univ j)
  have hK (j : TransverseMovieAxis movie) : count j ≤ K := Finset.le_sup (Finset.mem_univ j)
  have hWidth (j : TransverseMovieAxis movie) : width j ≤ sideBound := Finset.le_sup (Finset.mem_univ j)
  have hA (j : TransverseMovieAxis movie) : a ≤ side j :=
    sizes.min'_le _ (Finset.mem_image_of_mem side (Finset.mem_univ j))
  have hBuf (j : TransverseMovieAxis movie) : buffer ≤ g j :=
    buffers.min'_le _ (Finset.mem_image_of_mem g (Finset.mem_univ j))
  have hPosA : 0 < a := by
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp (sizes.min'_mem hSizes)
    change 0 < sizes.min' hSizes
    rw [← he]; exact ha j
  have hAFloor : floor ≤ a := by
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp (sizes.min'_mem hSizes)
    change floor ≤ sizes.min' hSizes
    rw [← he]; exact hFloorA j
  have hPosBuf : 0 < buffer := by
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp (buffers.min'_mem hBuffers)
    change 0 < buffers.min' hBuffers
    rw [← he]; exact hg j
  have hBufFloor : floor ≤ buffer := by
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp (buffers.min'_mem hBuffers)
    change floor ≤ buffers.min' hBuffers
    rw [← he]; exact hFloorG j
  refine ⟨minimum, buffer, a, K, sideBound, (hg sample).trans_le (hMin sample),
    (hFloorG sample).trans (hMin sample), hPosBuf, hBufFloor, hAFloor, hPosA, fun gapFloor => ?_⟩
  choose pad build using fun j => build j gapFloor
  let padding := choices.sup pad
  have hPad (j : TransverseMovieAxis movie) : pad j ≤ padding := Finset.le_sup (Finset.mem_univ j)
  refine ⟨padding, fun guard => ?_⟩
  choose base build using fun j => build j guard
  let baseMinimum := choices.sup base
  have hBase (j : TransverseMovieAxis movie) : base j ≤ baseMinimum := Finset.le_sup (Finset.mem_univ j)
  refine ⟨baseMinimum, ?_⟩
  intro j basePadding margin bound clearance hBasePad hClear A B hGeom hWide hLong bottom top band
    hStart hEnd hLo hHi forward hAllowed
  have hLower : if B.lower movie = A.lower movie then band.lower = A.lower movie + (bottom : ℤ)
      else band.lower + (pad j : ℤ) ≤ B.lower movie := by
    split_ifs at hLo ⊢ with he
    · exact hLo
    · have hp := Int.ofNat_le.mpr (hPad j); omega
  have hUpper : if B.upper movie = A.upper movie then band.upper = A.upper movie - (top : ℤ)
      else B.upper movie + (pad j : ℤ) ≤ band.upper := by
    split_ifs at hHi ⊢ with he
    · exact hHi
    · have hp := Int.ofNat_le.mpr (hPad j); omega
  have hLong' : 2 * (g j : ℤ) + (M : ℤ) ≤ A.upper j.val - A.lower j.val := by
    have hm := Int.ofNat_le.mpr (hMin j); omega
  obtain ⟨R⟩ := build j basePadding margin bound clearance ((hBase j).trans hBasePad) hClear A B
    (hGeom.weaken (hMin j) le_rfl le_rfl) hWide hLong' bottom top band hStart hEnd hLower hUpper forward hAllowed
  exact ⟨R.weaken (hA j) (Nat.mul_le_mul_left 2 (hK j)) (hBuf j) (hWidth j) (hPad j)⟩

end ContinuousRectangleTilings
