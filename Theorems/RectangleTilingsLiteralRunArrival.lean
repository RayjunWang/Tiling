import Theorems.RectangleTilingsSparsePaletteSeparation
import Theorems.RectangleTilingsLiteralPortArrivalBridges
import Theorems.RectangleTilingsParkedClipLayout

/-! Literal disjoint run outlets admit positive arrival bridges without
assuming an extra positive lane gap. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
noncomputable section

namespace ContinuousRectangleTilings

namespace ProjectedArray.LiteralMoviePorts

theorem footprints_zero_separated {M : ℕ+} {movie : Fin 4} {face : ℤ}
    {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}
    (S : LiteralMoviePorts M movie face upper bound forward U) :
    Pairwise fun p q => (S.footprint p).SeparatedBy (S.footprint q) 0 := by
  have hPos (p : Fin S.count) (j : Fin 3) : (S.footprint p).lower j < (S.footprint p).upper j := by
    by_cases hj : movie.succAbove j = S.normal p
    · change (S.box p).lower (movie.succAbove j) < (S.box p).upper (movie.succAbove j)
      rw [hj]
      exact S.normal_pos p
    · exact sub_pos.mp (S.transverse p (movie.succAbove j) hj).1
  intro p q hpq
  apply HalfOpenLatticeBox.separatedBy_zero_of_disjoint (hPos p) (hPos q)
  exact Set.disjoint_left.mpr fun u hu hv =>
    Finset.disjoint_left.mp (S.footprints_pairwiseDisjoint hpq)
      (((S.footprint p).mem_finsetCells_iff u).mpr hu) (((S.footprint q).mem_finsetCells_iff u).mpr hv)

/-- Full unchanged outlets extend to a later congruent cut by an actual
positive tiling. The source batch's proved disjointness suffices. -/
theorem exists_positiveRunArrival {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
      {face : ℤ} {upper bound : ℕ} {U : Finset (Site 4)}
      (S : LiteralMoviePorts M movie face upper bound true U)
      (arrival : ℤ) (arrivalMin : ℕ), face ≤ arrival → face ≡ arrival [ZMOD (M : ℤ)] →
      (∀ p j, j ≠ S.normal p → (minimum : ℤ) ≤ (S.box p).upper j - (S.box p).lower j) →
      ∃ X : Fin S.count → StraightMovieBridge M movie,
        (∀ p, (X p).outgoing = S.asPeriodicMovieClip p ∧
          (X p).cut = face ∧ (X p).arrival = arrival ∧
          arrivalMin ≤ (X p).arrivalWidth ∧ (X p).arrivalWidth < arrivalMin + (M : ℕ) ∧
          (X p).incoming.footprint = S.footprint p) ∧
        let middle := extrudedRegion movie face (arrival - face).toNat
          (Finset.univ.biUnion fun p => (S.footprint p).finsetCells)
        let incoming := Finset.univ.biUnion fun p => (X p).incoming.movieCells
        (Finset.univ.biUnion fun p => (X p).cells) = (U ∪ middle) ∪ incoming ∧
          FiniteRegionTiling P ((U ∪ middle) ∪ incoming) := by
  obtain ⟨minimum, hMin, fill⟩ := exists_positiveArrivalBridges hP movie
  refine ⟨minimum, hMin, ?_⟩
  intro M hM face upper bound U S arrival arrivalMin hTime hPhase hWidths
  exact fill M hM S arrival arrivalMin hTime hPhase 0 le_rfl hWidths S.footprints_zero_separated

end ProjectedArray.LiteralMoviePorts
end ContinuousRectangleTilings
