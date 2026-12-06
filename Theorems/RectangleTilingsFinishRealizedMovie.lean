import Theorems.RectangleTilingsClosedRealizedMovie

/-! Complete the actual directional movie once its literal channels
have been assembled as disjoint positive pieces. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
  (W : ScheduledMovieRealization S)

theorem finish_closedMovie {scale : ℕ}
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hBottom : (M : ℕ) ∣ bottom)
    (hLength : (M : ℕ) ∣ length) (hRaw : ∀ p ∈ I, (B p).IsNestedIn A)
    (A₁ L R B₁ : ArrayBoundary P movie scale) (left middle right : Finset (Site 4)) :
    let base := (projectedLatticeBox A movie).finsetCells
    let slabL := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabC := extrudedRegion movie S.time.lo length base
    let slabR := extrudedRegion movie S.outsideStart S.rightHeight base
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      ((W.wrappedPhysical ∩ slabL) ∪ left) (A.lower movie) S.leftHeight →
    PositiveArrayStage base A₁ B₁ ((W.wrappedPhysical ∩ slabC) ∪ middle) S.time.lo length →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∩ slabR) ∪ right) S.outsideStart S.rightHeight →
    L.PhaseMatched M A₁ → B₁.PhaseMatched M R →
    Disjoint (W.wrappedPhysical ∩ slabL) left →
    Disjoint (W.wrappedPhysical ∩ slabC) middle →
    Disjoint (W.wrappedPhysical ∩ slabR) right →
    FiniteRegionTiling P (((left ∪ middle) ∪ right) ∪ W.runChannels) →
    FiniteRegionTiling P (A.finsetCells \ W.rawPhysical) := by
  intro base slabL slabC slabR hL hC hR hJoinL hJoinR hDisL hDisC hDisR hChannels
  obtain ⟨stage, hDis⟩ := W.compose_closedMovie hM hBottom hLength hRaw A₁ L R B₁ left middle right
    hL hC hR hJoinL hJoinR hDisL hDisC hDisR
  exact literalDirectionalMovie_finish A I B movie scale (A.lower movie) (S.leftHeight + length + S.rightHeight)
    (((left ∪ middle) ∪ right) ∪ W.runChannels) rfl S.movieHeight_end.symm stage hDis hChannels

end ContinuousRectangleTilings.ScheduledMovieRealization
