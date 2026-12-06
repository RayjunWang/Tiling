import Theorems.RectangleTilingsClosedScheduledMovie
import Theorems.RectangleTilingsRealizedMovieRestoration
import Theorems.RectangleTilingsLiteralMovieFinish

/-! Join the two actual outside pieces to the exact collector and
restore whole scheduled runs across their shared cuts. -/

set_option autoImplicit false
set_option maxHeartbeats 4800000

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem wrappedPhysical_subset_ambient (hRaw : ∀ p ∈ I, (B p).IsNestedIn A) :
    W.wrappedPhysical ⊆ A.finsetCells := by
  intro u hu
  obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
  cases hr : (kind p).isBaseRun
  · exact (hRaw p hp).finsetCells_subset (by simpa [physicalBox, hr] using hu)
  · have he : W.physicalBox p = (W.packet ⟨p, hp, hr⟩).reserve := dif_pos ⟨hp, hr⟩
    rw [he] at hu
    exact (W.packet ⟨p, hp, hr⟩).geometry.in_ambient.finsetCells_subset hu

theorem compose_closedMovie {scale : ℕ}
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
    let channels := ((left ∪ middle) ∪ right) ∪ W.runChannels
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
      (W.rawPhysical ∪ channels) (A.lower movie) (S.leftHeight + length + S.rightHeight) ∧
    Disjoint W.rawPhysical channels := by
  intro base slabL slabC slabR hL hC hR hPhaseL hPhaseR hDisL hDisC hDisR channels
  let height := S.leftHeight + length + S.rightHeight
  let origin := A.lower movie
  let wrapped := W.wrappedPhysical
  have hPeriodL := (S.outside_phase_data hBottom hLength).1
  have hMidStart := S.leftHeight_end
  have hRightStart : origin + ((S.leftHeight + length : ℕ) : ℤ) = S.outsideStart := by
    push_cast
    unfold origin ScheduledDirectionalMovie.outsideStart
    omega
  have hC' : PositiveArrayStage base A₁ B₁ ((wrapped ∩ slabC) ∪ middle)
      (origin + (S.leftHeight : ℤ)) length := hMidStart.symm ▸ hC
  have hR' : PositiveArrayStage base R (ArrayBoundary.empty P movie scale) ((wrapped ∩ slabR) ∪ right)
      (origin + ((S.leftHeight + length : ℕ) : ℤ)) S.rightHeight := hRightStart.symm ▸ hR
  have hFirst := hL.append hC' hM hPeriodL hPhaseL
  have hBoth := hFirst.appendFinal hR' hM (dvd_add hPeriodL hLength) (hPhaseR.shiftHeight_left hPeriodL)
  have hPrism : extrudedRegion movie origin height base = A.finsetCells :=
    literalMovie_ambient_prism A movie origin height rfl S.movieHeight_end.symm
  have hParts : (slabL ∪ slabC) ∪ slabR = A.finsetCells := by
    have hLC := (extrudedRegion_append movie base origin S.leftHeight length).2
    rw [hMidStart] at hLC
    change slabL ∪ slabC = extrudedRegion movie origin (S.leftHeight + length) base at hLC
    have hLR := (extrudedRegion_append movie base origin (S.leftHeight + length) S.rightHeight).2
    rw [hRightStart] at hLR
    change extrudedRegion movie origin (S.leftHeight + length) base ∪ slabR = _ at hLR
    rw [hLC, hLR, hPrism]
  have hWrap : wrapped ⊆ (slabL ∪ slabC) ∪ slabR := hParts.symm ▸ W.wrappedPhysical_subset_ambient hRaw
  have hUnion : (((wrapped ∩ slabL) ∪ left) ∪ ((wrapped ∩ slabC) ∪ middle)) ∪ ((wrapped ∩ slabR) ∪ right) =
      wrapped ∪ ((left ∪ middle) ∪ right) := by
    ext u
    have hu (h : u ∈ wrapped) := hWrap h
    simp only [Finset.mem_inter, Finset.mem_union] at hu ⊢
    tauto
  have clear {slab U : Finset (Site 4)} (h : U ⊆ slab) (hd : Disjoint (wrapped ∩ slab) U) :
      Disjoint wrapped U := by
    apply Finset.disjoint_left.mpr
    intro u hw hu
    exact Finset.disjoint_left.mp hd (Finset.mem_inter.mpr ⟨hw, h hu⟩) hu
  have hApart : Disjoint wrapped ((left ∪ middle) ∪ right) :=
    Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
      ⟨clear (Finset.subset_union_right.trans hL.reserveSubset) hDisL,
        clear (Finset.subset_union_right.trans hC.reserveSubset) hDisC⟩,
      clear (Finset.subset_union_right.trans hR.reserveSubset) hDisR⟩
  change PositiveArrayStage base _ _
    ((((wrapped ∩ slabL) ∪ left) ∪ ((wrapped ∩ slabC) ∪ middle)) ∪ ((wrapped ∩ slabR) ∪ right))
    origin height at hBoth
  rw [hUnion] at hBoth
  exact W.restore_originalPhysical ((left ∪ middle) ∪ right) hBoth hApart

end ContinuousRectangleTilings.ScheduledMovieRealization
