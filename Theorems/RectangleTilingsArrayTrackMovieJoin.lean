import Theorems.RectangleTilingsArrayStripTiming

/-! Join the actual birth, simultaneous update, and reflected death stages. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem ArrayBoundary.PhaseMatched.of_common_keys {ι : Type*} {M : ℕ}
    {X Y : ArrayBoundary P movie scale} (I : Finset ι) (key : ι → ArrayCarrier P)
    (hX : X.carriers = I.image key) (hY : Y.carriers = I.image key)
    (hMatch : ∀ j ∈ I, Nat.ModEq M (X.height (key j)) (Y.height (key j))) :
    ArrayBoundary.PhaseMatched M X Y := by
  refine ⟨hX.trans hY.symm, ?_⟩
  intro p hp
  rw [hX] at hp
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
  exact hMatch j hj

/-- The fixed stage height suffices for the entire three-part movie.
Each cut exposes the same literal carrier keys with congruent heights.
The only reserved cells are the actual two oriented outlet families. -/
theorem PositiveArrayStage.join_literalTrackMovie {ι : Type*}
    {base : Finset (Site 3)} {L A U V B R : ArrayBoundary P movie scale}
    {F G : Finset (Site 4)} (I : Finset ι) (t : ι → ArrayTrack P)
    (key : ι → ArrayCarrier P) (M : ℕ+) (offset H : ℕ) (start : ℤ)
    (hM : ∀ W ∈ P, (W movie : ℕ) ∣ (M : ℕ))
    (hOffset : (M : ℕ) ∣ offset) (hH : (M : ℕ) ∣ H) (hRoom : offset + (M : ℕ) ≤ H)
    (left : PositiveArrayStage base L A F start H)
    (middle : PositiveArrayStage base U V ∅ (start + (H : ℤ)) H)
    (rightBackward : PositiveArrayStage base R B G (start + ((H + H : ℕ) : ℤ)) H)
    (hA : A.carriers = I.image key) (hU : U.carriers = I.image key)
    (hV : V.carriers = I.image key) (hB : B.carriers = I.image key)
    (hSource : ∀ q ∈ I, (t q).source.height < (M : ℕ))
    (hUHeight : ∀ q ∈ I, U.height (key q) = (t q).source.height)
    (hVHeight : ∀ q ∈ I, V.height (key q) = ((t q).after movie).height)
    (hAHeight : ∀ q ∈ I, A.height (key q) =
      (parallelArrayStripMode M (offset + ·) ((t q).birthRow M)).getD (t q).source.height)
    (hBHeight : ∀ q ∈ I, B.height (key q) =
      (parallelArrayStripMode M (fun r => H - (offset + r)) ((t q).deathColumn M movie)).getD
        (H - (((t q).after movie).height % (M : ℕ)))) :
    let last := start + ((H + H : ℕ) : ℤ)
    PositiveArrayStage base L ((R.timeReverse H).shiftHeight (H + H))
      (F ∪ reflectRegion movie (last + last + (H : ℤ)) G) start (H + H + H) := by
  intro last
  have leftCut : ArrayBoundary.PhaseMatched M.val A U := by
    apply ArrayBoundary.PhaseMatched.of_common_keys I key hA hU
    intro q hq
    rw [hAHeight q hq, hUHeight q hq]
    exact (t q).birthMode_height_phase M offset hOffset (hSource q hq)
  have rightCut : ArrayBoundary.PhaseMatched M.val V (B.timeReverse H) := by
    have hBR : (B.timeReverse H).carriers = I.image key := hB
    apply ArrayBoundary.PhaseMatched.of_common_keys I key hV hBR
    intro q hq
    have hMem : key q ∈ B.carriers := by rw [hB]; exact Finset.mem_image_of_mem _ hq
    rw [hVHeight q hq, B.timeReverse_height_of_mem H hMem, hBHeight q hq]
    exact ((t q).deathMode_height_phase M movie offset H hOffset hH hRoom).symm
  have joined := left.append_parallelMovie middle rightBackward.timeReverse hM hH hH leftCut rightCut
  simpa only [Finset.union_empty, last] using joined

end ContinuousRectangleTilings.ProjectedArray

