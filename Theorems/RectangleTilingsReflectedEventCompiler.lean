import Theorems.RectangleTilingsRefinedEventCompiler
import Theorems.RectangleTilingsArrayMovieReflection
import Theorems.RectangleTilingsProtectedArrayRowPorts

/-! Reflect the whole compiled event into a literal backward interface. -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

namespace LiteralCohortTags

/-- Reflection swaps the exact initial and ending tags and mirrors their
literal height. Widths and projected geometry are unchanged. -/
theorem mem_reflected_tag_iff {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ)
    (start : ℤ) (H : ℕ) (center : ℤ) (t : ι × Bool) :
    let level' (p : ι) := center - (level p + (len p : ℤ))
    let start' := center - (start + (H : ℤ))
    (t.1, !t.2) ∈ tags S level' len start' (start' + (H : ℤ)) ↔
      t ∈ tags S level len start (start + (H : ℤ)) := by
  rcases t with ⟨p, b⟩
  intro level' start'
  rw [mem_tags, mem_tags]
  cases b <;> simp only [height, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false, level', start']
  all_goals
    constructor <;> rintro ⟨hp, hLen, hLo, hHi⟩ <;> exact ⟨hp, hLen, by omega, by omega⟩

/-- The reflected physical band has exactly the reflected original holes,
with literal clipped times and unchanged projected footprints. -/
theorem physicalBandPunctures_reflect {ι : Type} (S : Finset ι) (movie : Fin 4)
    (center start : ℤ) (H : ℕ) (level : ι → ℤ) (len : ι → ℕ) (F : ι → Finset (Site 3)) :
    reflectRegion movie center (physicalBandPunctures S movie start H level len F) =
      physicalBandPunctures S movie (center - (start + (H : ℤ))) H
        (fun p => center - (level p + (len p : ℤ))) len F := by
  unfold physicalBandPunctures
  rw [reflectRegion_biUnion]
  apply Finset.biUnion_congr rfl
  intro t _
  have hInter (U V : Finset (Site 4)) : reflectRegion movie center (U ∩ V) =
      reflectRegion movie center U ∩ reflectRegion movie center V := by
    ext u
    simp only [mem_reflectRegion, Finset.mem_inter]
  rw [hInter, reflectRegion_movie_extruded, reflectRegion_movie_extruded]

end LiteralCohortTags

namespace ProjectedArray.PositiveArrayStage

/-- Reflect a complete forward event, including its physical holes,
literal ports and boundary inventory. The stream boxes meet the actual
new lower face, and every atom's height becomes its literal complement. -/
theorem reflect_compiledEvent {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {scale upper bound H : ℕ} {start : ℤ} {base : Finset (Site 3)}
    {physical ports : Finset (Site 4)} {inventory : ArrayBoundary P movie scale}
    (stage : PositiveArrayStage base (ArrayBoundary.empty P movie scale) inventory (physical ∪ ports) start H)
    (S : LiteralMoviePorts M movie (start + (H : ℤ)) upper bound true ports)
    (center width guard : ℤ)
    (hWidth : ∀ t j, j ≠ S.normal t → width ≤ (S.box t).upper j - (S.box t).lower j)
    (hApart : Pairwise fun t u => (S.footprint t).SeparatedBy (S.footprint u) guard) :
    let start' := center - (start + (H : ℤ))
    let R := S.reflect center
    (∀ t j, j ≠ R.normal t → width ≤ (R.box t).upper j - (R.box t).lower j) ∧
    (Pairwise fun t u => (R.footprint t).SeparatedBy (R.footprint u) guard) ∧
    PositiveArrayStage base (inventory.reflectHeight H) (ArrayBoundary.empty P movie scale)
      (reflectRegion movie center physical ∪ reflectRegion movie center ports) start' H := by
  intro start' R
  have hStage := stage.reflect center
  rw [reflectRegion_union] at hStage
  have hOut (A : ArrayBoundary P movie scale) (h : A.carriers = ∅) :
      A.above start' H = ∅ := by
    simp [ArrayBoundary.above, arrayOutputTail, h]
  have hA := hOut ((ArrayBoundary.empty P movie scale).reflectHeight H) rfl
  have hE := hOut (ArrayBoundary.empty P movie scale) rfl
  refine ⟨?_, ?_, ⟨?_, ?_, hStage.reserveSubset, ?_, ?_, ?_⟩⟩
  · intro t j hj
    have h := hWidth t j hj
    change width ≤ ((S.box t).reflect movie center).upper j - ((S.box t).reflect movie center).lower j
    by_cases he : j = movie
    · subst j
      simp only [HalfOpenLatticeBox.reflect, Function.update_self]
      omega
    · simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne he] using h
  · intro t u h
    change (projectedLatticeBox ((S.box t).reflect movie center) movie).SeparatedBy
      (projectedLatticeBox ((S.box u).reflect movie center) movie) guard
    simpa only [projectedLatticeBox_reflect_movie] using hApart h
  · exact hStage.inputFits
  · intro p hp
    exact (Finset.notMem_empty p hp).elim
  · simp [hE]
  · simpa only [hA, hE] using hStage.reserveDisjoint
  · simpa only [hA, hE] using hStage.positive

end ProjectedArray.PositiveArrayStage

end ContinuousRectangleTilings
