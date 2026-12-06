import Theorems.RectangleTilingsFinishRealizedMovie

/-! A literal whole stream includes the original direct-run ports.
When the physical wrapper is removed, those ports are restored
exactly once as part of their complete positive stream. -/

set_option autoImplicit false
set_option maxHeartbeats 5100000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

private theorem clip_reserve (wrapped streams slab : Finset (Site 4)) :
    (wrapped ∪ streams) ∩ slab = (wrapped ∩ slab) ∪ ((streams \ wrapped) ∩ slab) := by
  ext u
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

theorem finish_closedMovie_of_whole_channel_inventory {scale : ℕ}
    (hM : ∀ B ∈ P, (B movie : ℕ) ∣ (M : ℕ))
    (hBottom : (M : ℕ) ∣ bottom) (hLength : (M : ℕ) ∣ length)
    (hRaw : ∀ p ∈ I, (B p).IsNestedIn A)
    (A₁ L R B₁ : ArrayBoundary P movie scale) (streams : Finset (Site 4))
    (hInside : streams ⊆ A.finsetCells)
    (hOwners : streams ∩ W.wrappedPhysical = W.runChannels) :
    let base := (projectedLatticeBox A movie).finsetCells
    let slabL := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabC := extrudedRegion movie S.time.lo length base
    let slabR := extrudedRegion movie S.outsideStart S.rightHeight base
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      ((W.wrappedPhysical ∪ streams) ∩ slabL) (A.lower movie) S.leftHeight →
    PositiveArrayStage base A₁ B₁
      ((W.wrappedPhysical ∪ streams) ∩ slabC) S.time.lo length →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∪ streams) ∩ slabR) S.outsideStart S.rightHeight →
    L.PhaseMatched M A₁ → B₁.PhaseMatched M R →
    FiniteRegionTiling P streams →
    FiniteRegionTiling P (A.finsetCells \ W.rawPhysical) := by
  intro base slabL slabC slabR hL hC hR hJoinL hJoinR hStreams
  let free := streams \ W.wrappedPhysical
  have hParts : (slabL ∪ slabC) ∪ slabR = A.finsetCells := by
    have hLeft := (extrudedRegion_append movie base (A.lower movie) S.leftHeight length).2
    rw [S.leftHeight_end] at hLeft
    change slabL ∪ slabC = extrudedRegion movie (A.lower movie) (S.leftHeight + length) base at hLeft
    have hStart : A.lower movie + ((S.leftHeight + length : ℕ) : ℤ) = S.outsideStart := by
      rw [Nat.cast_add, ← add_assoc, S.leftHeight_end]
      rfl
    have hRight := (extrudedRegion_append movie base (A.lower movie) (S.leftHeight + length) S.rightHeight).2
    rw [hStart] at hRight
    change extrudedRegion movie (A.lower movie) (S.leftHeight + length) base ∪ slabR = _ at hRight
    rw [hLeft, hRight]
    exact literalMovie_ambient_prism A movie (A.lower movie) (S.leftHeight + length + S.rightHeight) rfl S.movieHeight_end.symm
  have hExtra : ((free ∩ slabL) ∪ (free ∩ slabC)) ∪ (free ∩ slabR) = free := by
    ext u
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · tauto
    · intro hu
      have hSlabs := (hParts.symm ▸ hInside (Finset.mem_sdiff.mp hu).1 : u ∈ (slabL ∪ slabC) ∪ slabR)
      simp only [Finset.mem_union] at hSlabs
      tauto
  have hTogether : (((free ∩ slabL) ∪ (free ∩ slabC)) ∪ (free ∩ slabR)) ∪ W.runChannels = streams := by
    rw [hExtra, ← hOwners]
    ext u
    simp only [free, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have clear (slab : Finset (Site 4)) : Disjoint (W.wrappedPhysical ∩ slab) (free ∩ slab) := by
    apply Finset.disjoint_left.mpr
    intro u hw hu
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).1).2 (Finset.mem_inter.mp hw).1
  rw [clip_reserve] at hL hC hR
  exact W.finish_closedMovie hM hBottom hLength hRaw A₁ L R B₁
    (free ∩ slabL) (free ∩ slabC) (free ∩ slabR) hL hC hR hJoinL hJoinR
    (clear slabL) (clear slabC) (clear slabR) (hTogether.symm ▸ hStreams)

end ContinuousRectangleTilings.ScheduledMovieRealization
