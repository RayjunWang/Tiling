import Theorems.RectangleTilingsBilateralMachineRecoding
import Theorems.RectangleTilingsScheduledRunRecodingHandoff

/-! A positive exact handoff retains the true charge of the whole source
in the recoded output. Both movie orientations use their literal face. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.RecodingLayout

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper countBound : ℕ}
  {forward : Bool} {U : Finset (Site 4)} {S : LiteralMoviePorts M movie face upper countBound forward U}
  {W : EventInterval} {base : HalfOpenLatticeBox 3} {ι : Type}
  {I : Finset ι} {obstacle : ι → HalfOpenLatticeBox 3} {minimum central gap margin : ℕ}

theorem source_disjoint_input_of_face
    (L : RecodingLayout S W base I obstacle minimum central gap margin)
    (hFace : (if forward then W.lower else W.upper) = face) :
    Disjoint U L.inputRegion := by
  apply Finset.disjoint_left.mpr
  intro x hx hIn
  have hSlab := (mem_extrudedRegion _ _ _ _ _).mp (L.regions_subset_slab (Finset.mem_union_left _ hIn))
  rw [← S.cover] at hx
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hx
  have hMem := ((S.box p).mem_finsetCells_iff x).mp hp movie
  have hAt := S.on_face p
  have hW := W.width_cast
  cases forward
  · simp only [Bool.false_eq_true, if_false] at hFace hAt
    omega
  · simp only [if_true] at hFace hAt
    omega

theorem output_charge_eq_source_of_positive_handoff (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (L : RecodingLayout S W base I obstacle minimum central gap margin)
    (hPeriod : (M : ℕ) ∣ W.width) (hFace : (if forward then W.lower else W.upper) = face)
    (hPositive : FiniteRegionTiling P (U ∪ L.inputRegion)) :
    finiteRegionCharge P L.outputRegion = finiteRegionCharge P U := by
  have hi := L.source_disjoint_input_of_face hFace
  obtain ⟨hio, hZero⟩ := L.clips_disjoint_and_charge_zero hP hM hPeriod
  have hSource := hPositive.charge_eq_zero
  rw [finiteRegionCharge_union _ _ _ hi] at hSource
  rw [finiteRegionCharge_union _ _ _ hio] at hZero
  linear_combination (norm := abel) hZero - hSource

theorem exists_uniform_positive_sourceInputs_atFace (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ floor : ℕ, 0 < floor ∧
      ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      ∀ {face : ℤ} {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}
        {S : LiteralMoviePorts M movie face upper bound forward U}
        {W : EventInterval} {base : HalfOpenLatticeBox 3} {ι : Type} {I : Finset ι}
        {obstacle : ι → HalfOpenLatticeBox 3} {minimum central gap margin : ℕ},
      ∀ (L : RecodingLayout S W base I obstacle minimum central gap margin),
      (if forward then W.lower else W.upper) = face →
      (∀ p j, j ≠ S.normal p → (floor : ℤ) ≤ (S.box p).upper j - (S.box p).lower j) →
      FiniteRegionTiling P (U ∪ L.inputRegion) := by
  obtain ⟨floor, hFloor, fill⟩ := exists_uniform_positive_sourceInputs hP movie
  refine ⟨floor, hFloor, ?_⟩
  intro M hM face upper bound forward U S W base ι I obstacle minimum central gap margin L hFace hWidth
  apply fill M hM S W base I obstacle minimum central gap margin L
  · intro p
    have h := S.asPeriodicMovieClip_endpoints p
    cases forward
    · simpa only [Bool.false_eq_true, if_false, ← hFace] using h
    · simp only [if_true] at hFace h ⊢
      change (S.asPeriodicMovieClip p).start + (S.movieWidth p : ℤ) = W.lower
      omega
  · intro p j hj
    have hne : movie.succAbove j ≠ S.normal p := fun he =>
      hj (Fin.succAbove_right_injective (he.trans (S.clipNormal_eq p).symm))
    exact hWidth p (movie.succAbove j) hne

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.RecodingLayout

