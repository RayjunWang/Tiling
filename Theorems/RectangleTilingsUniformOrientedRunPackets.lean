import Theorems.RectangleTilingsUniformRunPackets
import Theorems.RectangleTilingsOrientedScheduledRuns

/-! One choice of actual wrapper thresholds for all three long base axes. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

def OrientedScheduledRunPacket.weaken {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
    {M bottom top expansion a K a' K' : ℕ} {band : EventInterval} {forward : Bool}
    (R : OrientedScheduledRunPacket P A B movie normal M bottom top expansion a K band forward) (ha : a' ≤ a) (hK : K ≤ K') :
    OrientedScheduledRunPacket P A B movie normal M bottom top expansion a' K' band forward where
  reserve := R.reserve
  count := R.count
  port := R.port
  geometry := R.geometry
  periodic_base := R.periodic_base
  count_le := R.count_le.trans hK
  port_geometry p :=
    let h := R.port_geometry p
    ⟨h.1, h.2.1, h.2.2.1, fun j hj => (Int.ofNat_le.mpr ha).trans (h.2.2.2 j hj)⟩
  port_disjoint := R.port_disjoint
  avoids_hole := R.avoids_hole
  footprint := R.footprint
  positive := R.positive

/-- The finite set of possible long directions gives one minimum,
event padding and port budget, all chosen before the physical count
and the bounded side catalogue. -/
theorem TwoAxisCondition.exists_uniform_oriented_scheduledRunPackets_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∃ minimum padding a K : ℕ, 0 < minimum ∧ 0 < a ∧
    ∀ normal : TransverseMovieAxis movie, ∀ basePadding margin bound clearance : ℕ,
      padding ≤ basePadding → basePadding + (M : ℕ) + margin ≤ clearance →
      ∀ (A B : HalfOpenLatticeBox 4),
      DirectionalHoleAdmissible A B movie M minimum bound clearance (.baseRun normal.val normal.property) →
      (∀ j ≠ normal.val, (bound : ℤ) < A.upper j - A.lower j) →
      ∀ (bottom top : ℕ) (band : EventInterval),
      A.lower movie + (bottom : ℤ) ≤ band.lower → band.upper ≤ A.upper movie - (top : ℤ) →
      (if B.lower movie = A.lower movie then band.lower = A.lower movie + (bottom : ℤ)
        else band.lower + (padding : ℤ) ≤ B.lower movie) →
      (if B.upper movie = A.upper movie then band.upper = A.upper movie - (top : ℤ)
        else B.upper movie + (padding : ℤ) ≤ band.upper) →
      ∀ forward : Bool, (if forward then B.upper movie ≠ A.upper movie else B.lower movie ≠ A.lower movie) →
      Nonempty (OrientedScheduledRunPacket P A B movie normal.val M bottom top (bound + 2 * basePadding + M) a K band forward) := by
  classical
  let sample : TransverseMovieAxis movie := ⟨movie.succAbove 0, Fin.succAbove_ne _ _⟩
  have h (j : TransverseMovieAxis movie) := hP.exists_oriented_scheduledRunPacket_four movie j.val j.property
  choose threshold hThreshold derive using h
  let choices : Finset (TransverseMovieAxis movie) := Finset.univ
  refine ⟨choices.sup threshold, (hThreshold sample).trans_le (Finset.le_sup (Finset.mem_univ sample)), ?_⟩
  intro M hM hGuard
  have hGate (j : TransverseMovieAxis movie) : threshold j ≤ (M : ℕ) :=
    (Finset.le_sup (f := threshold) (Finset.mem_univ j)).trans hGuard
  choose g p side count hg ha build using fun j => derive j M hM (hGate j)
  let minimum := choices.sup g
  let padding := choices.sup p
  let K := choices.sup count
  let sizes := choices.image side
  have hSizes : sizes.Nonempty := ⟨side sample, Finset.mem_image_of_mem side (Finset.mem_univ sample)⟩
  let a := sizes.min' hSizes
  have hMin (j : TransverseMovieAxis movie) : g j ≤ minimum := Finset.le_sup (Finset.mem_univ j)
  have hPad (j : TransverseMovieAxis movie) : p j ≤ padding := Finset.le_sup (Finset.mem_univ j)
  have hK (j : TransverseMovieAxis movie) : count j ≤ K := Finset.le_sup (Finset.mem_univ j)
  have hA (j : TransverseMovieAxis movie) : a ≤ side j :=
    sizes.min'_le (side j) (Finset.mem_image_of_mem side (Finset.mem_univ j))
  have hPos : 0 < a := by
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp (sizes.min'_mem hSizes)
    change 0 < sizes.min' hSizes
    rw [← he]
    exact ha j
  refine ⟨minimum, padding, a, K, (hg sample).trans_le (hMin sample), hPos, ?_⟩
  intro j basePadding margin bound clearance hPadd hClear A B hG hWide bottom top band hL hU hBL hBU forward hAllowed
  have hPadCast : (p j : ℤ) ≤ (padding : ℤ) := Int.ofNat_le.mpr (hPad j)
  have hLower : if B.lower movie = A.lower movie then band.lower = A.lower movie + (bottom : ℤ)
      else band.lower + (p j : ℤ) ≤ B.lower movie := by
    by_cases he : B.lower movie = A.lower movie
    · simpa only [if_pos he] using hBL
    · rw [if_neg he] at hBL ⊢
      omega
  have hUpper : if B.upper movie = A.upper movie then band.upper = A.upper movie - (top : ℤ)
      else B.upper movie + (p j : ℤ) ≤ band.upper := by
    by_cases he : B.upper movie = A.upper movie
    · simpa only [if_pos he] using hBU
    · rw [if_neg he] at hBU ⊢
      omega
  obtain ⟨R⟩ := build j basePadding margin bound clearance ((hPad j).trans hPadd) hClear A B
    (hG.weaken (hMin j) le_rfl le_rfl) hWide bottom top band hL hU hLower hUpper forward hAllowed
  exact ⟨R.weaken (hA j) (hK j)⟩

end ContinuousRectangleTilings

