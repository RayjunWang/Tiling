import Theorems.RectangleTilingsProtectedRunSource
import Theorems.RectangleTilingsUniformOrientedRunPacketsFloor

/-! Choose common source width, count and padding budgets over the three
actual base directions before allocating any physical run. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

def ProtectedRunSource.weakenBounds {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {M : ℕ+} {bottom top expansion a K buffer a' K' : ℕ}
    {band : EventInterval} {forward : Bool}
    (R : ProtectedRunSource P A B movie normal M bottom top expansion a K buffer band forward)
    (ha : a' ≤ a) (hK : K ≤ K') :
    ProtectedRunSource P A B movie normal M bottom top expansion a' K' buffer band forward :=
  ⟨R.packet.weakenBounds ha hK, R.normal_periodic, R.on_face, R.far_port_end, R.boundary_ports⟩

theorem TwoAxisCondition.exists_uniform_protectedRunSources_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) → ∀ floor : ℕ,
    ∃ minimum a K extra : ℕ, 0 < minimum ∧ floor ≤ minimum ∧ floor ≤ a ∧ 0 < a ∧
    ∀ gapFloor : ℕ, ∃ padding : ℕ,
    ∀ guard : ℕ, ∃ baseMinimum : ℕ,
    ∀ (normal : TransverseMovieAxis movie)
      (A B : HalfOpenLatticeBox 4) (bottom top basePadding margin bound clearance buffer : ℕ)
      (band : EventInterval),
      0 < buffer → baseMinimum ≤ basePadding → basePadding + (M : ℕ) + margin ≤ clearance →
      DirectionalHoleAdmissible A B movie M minimum bound clearance (.baseRun normal.val normal.property) →
      (∀ j ≠ normal.val, (bound : ℤ) < A.upper j - A.lower j) →
      2 * (buffer : ℤ) + 2 * (max minimum buffer : ℤ) + (M : ℤ) ≤ A.upper normal.val - A.lower normal.val →
      A.lower movie + (bottom : ℤ) ≤ band.lower → band.upper ≤ A.upper movie - (top : ℤ) →
      (if B.lower movie = A.lower movie then band.lower = A.lower movie + (bottom : ℤ)
        else band.lower + (padding : ℤ) ≤ B.lower movie) →
      (if B.upper movie = A.upper movie then band.upper = A.upper movie - (top : ℤ)
        else B.upper movie + (padding : ℤ) ≤ band.upper) →
      ∀ forward : Bool, (if forward then B.upper movie ≠ A.upper movie else B.lower movie ≠ A.lower movie) →
        ∃ R : ProtectedRunSource P A B movie normal.val M bottom top
            (bound + 2 * basePadding + (M : ℕ)) a K buffer band forward,
          (∀ p j, j ≠ normal.val →
            (R.packet.port p).upper j - (R.packet.port p).lower j ≤
              (extra : ℤ)) ∧
          (Pairwise fun p q => (R.packet.port p).SeparatedBy (R.packet.port q) (gapFloor : ℤ)) ∧
          ∃ S : RunPortSupportGroups R.packet.port movie normal.val guard, S.HasBoundedFootprints padding := by
  classical
  let sample : TransverseMovieAxis movie := ⟨movie.succAbove 0, Fin.succAbove_ne _ _⟩
  have source (j : TransverseMovieAxis movie) := hP.exists_uniform_protectedRunSource_four movie j.val j.property
  choose threshold hThreshold make using source
  let axes : Finset (TransverseMovieAxis movie) := Finset.univ
  refine ⟨axes.sup threshold, (hThreshold sample).trans_le (Finset.le_sup (Finset.mem_univ sample)), ?_⟩
  intro M hM hThreshold' floor
  have hTh (j : TransverseMovieAxis movie) : threshold j ≤ (M : ℕ) :=
    (Finset.le_sup (f := threshold) (Finset.mem_univ j)).trans hThreshold'
  choose g sides counts extras hg hGF hAF ha layout using fun j => make j M hM (hTh j) floor
  let minimum := axes.sup g
  let K := axes.sup counts
  let extra := axes.sup extras
  let sizes := axes.image sides
  have hSizes : sizes.Nonempty := ⟨sides sample, Finset.mem_image_of_mem sides (Finset.mem_univ sample)⟩
  let a := sizes.min' hSizes
  have hMinimum (j : TransverseMovieAxis movie) : g j ≤ minimum := Finset.le_sup (Finset.mem_univ j)
  have hK (j : TransverseMovieAxis movie) : counts j ≤ K := Finset.le_sup (Finset.mem_univ j)
  have hA (j : TransverseMovieAxis movie) : a ≤ sides j :=
    sizes.min'_le (sides j) (Finset.mem_image_of_mem sides (Finset.mem_univ j))
  have haPos : 0 < a := by
    obtain ⟨j, _, h⟩ := Finset.mem_image.mp (sizes.min'_mem hSizes)
    change 0 < sizes.min' hSizes
    rw [← h]
    exact ha j
  have hFloor : floor ≤ a := by
    obtain ⟨j, _, h⟩ := Finset.mem_image.mp (sizes.min'_mem hSizes)
    change floor ≤ sizes.min' hSizes
    rw [← h]
    exact hAF j
  refine ⟨minimum, a, K, extra, (hg sample).trans_le (hMinimum sample),
    (hGF sample).trans (hMinimum sample), hFloor, haPos, ?_⟩
  intro gapFloor
  choose p layout using fun j => layout j gapFloor
  let padding := axes.sup p
  have hPadding (j : TransverseMovieAxis movie) : p j ≤ padding := Finset.le_sup (Finset.mem_univ j)
  refine ⟨padding, fun guard => ?_⟩
  choose base build using fun j => layout j guard
  let budget := axes.sup base
  refine ⟨budget, ?_⟩
  intro j A B bottom top basePadding margin bound clearance buffer band hBuf hBase hClear hGeom hWide hRoom
    hL hU hBL hBU forward hAllowed
  have hPInt : (p j : ℤ) ≤ (padding : ℤ) := Int.ofNat_le.mpr (hPadding j)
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
  have hBase' : base j ≤ basePadding := (Finset.le_sup (f := base) (Finset.mem_univ j)).trans hBase
  have hRoom' : 2 * (buffer : ℤ) + 2 * (max (g j) buffer : ℤ) + (M : ℤ) ≤ A.upper j.val - A.lower j.val := by
    have hgInt : (g j : ℤ) ≤ minimum := Int.ofNat_le.mpr (hMinimum j)
    have hm : max (g j : ℤ) (buffer : ℤ) ≤ max (minimum : ℤ) (buffer : ℤ) := max_le_max_right _ hgInt
    omega
  obtain ⟨R, hPortBound, hProtected, S, hGroup⟩ := build j A B bottom top basePadding margin bound clearance buffer band hBuf hBase' hClear
    (hGeom.weaken (hMinimum j) le_rfl le_rfl) hWide hRoom' hL hU hLower hUpper forward hAllowed
  refine ⟨R.weakenBounds (hA j) (hK j), ?_, hProtected, S, hGroup.weaken (hPadding j)⟩
  intro q k hk
  have he : (extras j : ℤ) ≤ (extra : ℤ) :=
    Int.ofNat_le.mpr (Finset.le_sup (Finset.mem_univ j))
  exact (hPortBound q k hk).trans he

end ContinuousRectangleTilings
