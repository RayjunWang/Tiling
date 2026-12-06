import Theorems.RectangleTilingsArrayTrackMovieJoin
import Theorems.RectangleTilingsSelectedArrayUpdates

/-! The two emitting ends of the array machine can enclose a longer
periodic middle, whose array updates occupy only their original tracks. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

structure ParallelArrayMovieParts (M : ℕ+) (base : Finset (Site 3))
    (input output : ArrayBoundary P movie scale) (forward backward : Finset (Site 4))
    (start : ℤ) (H middleHeight : ℕ) where
  afterBirth : ArrayBoundary P movie scale
  middleInput : ArrayBoundary P movie scale
  updated : Finset (ArrayCarrier P)
  beforeDeath : ArrayBoundary P movie scale
  afterDeath : ArrayBoundary P movie scale
  birthStage : PositiveArrayStage base input afterBirth forward start H
  deathStage : PositiveArrayStage base beforeDeath afterDeath backward
    (start + ((H + middleHeight : ℕ) : ℤ)) H
  birthJoin : afterBirth.PhaseMatched M middleInput
  deathJoin :
    (middleInput.upwardBy (ArrayBoundary.incrementSelected (movie := movie) updated)).PhaseMatched M beforeDeath
  ordinaryMiddle : PositiveArrayStage base middleInput
    (middleInput.upwardBy (ArrayBoundary.incrementSelected (movie := movie) updated)) ∅
    (start + (H : ℤ)) middleHeight
  output_eq : afterDeath.shiftHeight (H + middleHeight) = output

namespace ParallelArrayMovieParts

variable {M : ℕ+} {base : Finset (Site 3)}
  {A B : ArrayBoundary P movie scale} {F G : Finset (Site 4)}
  {start : ℤ} {H middleHeight : ℕ}

/-- Replace only the physical middle. The same literal join keys still
connect to both outward array stages. -/
theorem replace_middle (X : ParallelArrayMovieParts M base A B F G start H middleHeight)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hH : (M : ℕ) ∣ H) (hMiddle : (M : ℕ) ∣ middleHeight) (reserve : Finset (Site 4))
    (stage : PositiveArrayStage base X.middleInput
      (X.middleInput.upwardBy (ArrayBoundary.incrementSelected (movie := movie) X.updated))
      reserve (start + (H : ℤ)) middleHeight) :
    PositiveArrayStage base A B ((F ∪ reserve) ∪ G) start (H + middleHeight + H) := by
  rw [← X.output_eq]
  exact X.birthStage.append_parallelMovie stage X.deathStage hM hH hMiddle X.birthJoin X.deathJoin

theorem positive (X : ParallelArrayMovieParts M base A B F G start H middleHeight)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hH : (M : ℕ) ∣ H) (hMiddle : (M : ℕ) ∣ middleHeight) :
    PositiveArrayStage base A B (F ∪ G) start (H + middleHeight + H) := by
  simpa only [Finset.union_empty] using X.replace_middle hM hH hMiddle ∅ X.ordinaryMiddle

end ParallelArrayMovieParts

/-- Read the individual congruences at both exposed machine faces. Both
positive outer stages may then be used with a different middle tiling. -/
theorem literalTrackMovie_phaseJoins {ι : Type*}
    {A U V B : ArrayBoundary P movie scale} (I : Finset ι) (t : ι → ArrayTrack P)
    (key : ι → ArrayCarrier P) (M : ℕ+) (offset H : ℕ)
    (hOffset : (M : ℕ) ∣ offset) (hH : (M : ℕ) ∣ H) (hRoom : offset + (M : ℕ) ≤ H)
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
    A.PhaseMatched M U ∧ V.PhaseMatched M (B.timeReverse H) := by
  constructor
  · apply ArrayBoundary.PhaseMatched.of_common_keys I key hA hU
    intro q hq
    rw [hAHeight q hq, hUHeight q hq]
    exact (t q).birthMode_height_phase M offset hOffset (hSource q hq)
  · have hBR : (B.timeReverse H).carriers = I.image key := hB
    apply ArrayBoundary.PhaseMatched.of_common_keys I key hV hBR
    intro q hq
    have hMem : key q ∈ B.carriers := by rw [hB]; exact Finset.mem_image_of_mem _ hq
    rw [hVHeight q hq, B.timeReverse_height_of_mem H hMem, hBHeight q hq]
    exact ((t q).deathMode_height_phase M movie offset H hOffset hH hRoom).symm

end ContinuousRectangleTilings.ProjectedArray
