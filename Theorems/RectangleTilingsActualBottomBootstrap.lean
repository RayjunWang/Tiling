import Theorems.RectangleTilingsActualInitialOutsideCut
import Theorems.RectangleTilingsRealizedBottomCap
import Theorems.RectangleTilingsOutgoingSliceWaiting

/-! The genuine periodic bottom cap supplies its own positive seed.
Its exact stationary physical inventory extends to the first original
event or, when there is none, to the literal collector.  The zero-gap
case uses the cap itself and does not create a fictitious positive cell.
-/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem bootstrap_from_actualBottomCap {scale : ℕ}
    (hBottom : 0 < bottom) (hPeriod : (M : ℕ) ∣ bottom)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (hCap : PositiveArrayStage (projectedLatticeBox A movie).finsetCells
      (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
      (W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie) bottom (projectedLatticeBox A movie).finsetCells)
      (A.lower movie) bottom) :
    PositiveArrayStage (projectedLatticeBox A movie).finsetCells
      (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
      (W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie) (bottom + S.initialOutsideWidth)
        (projectedLatticeBox A movie).finsetCells)
      (A.lower movie) (bottom + S.initialOutsideWidth) := by
  by_cases hZero : S.initialOutsideWidth = 0
  · simpa only [hZero, Nat.add_zero] using hCap
  have hGap : A.lower movie + (bottom : ℤ) < S.initialOutsideCut := by
    have hw := S.initialOutsideWidth_cast
    have hp : (0 : ℤ) < S.initialOutsideWidth := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hZero)
    omega
  have hFull := W.initialPhysical_reserve_exact hNest hGap
  let base := (projectedLatticeBox A movie).finsetCells
  let physical := S.initialPhysicalBase
  have hPhysical : physical ⊆ base := by
    apply Finset.biUnion_subset.mpr
    intro p hp
    have hi := (Finset.mem_filter.mp hp).1
    have hn : (projectedLatticeBox (B p) movie).IsNestedIn (projectedLatticeBox A movie) :=
      fun j => hNest p hi (movie.succAbove j)
    exact hn.finsetCells_subset
  have hEnd : A.lower movie + ((bottom + S.initialOutsideWidth : ℕ) : ℤ) = S.initialOutsideCut := by
    rw [Nat.cast_add, S.initialOutsideWidth_cast]
    ring
  have restriction (lo : ℤ) (len : ℕ)
      (hl : A.lower movie ≤ lo) (hu : lo + (len : ℤ) ≤ S.initialOutsideCut) :
      extrudedRegion movie lo len physical = W.wrappedPhysical ∩ extrudedRegion movie lo len base := by
    ext u
    constructor
    · intro hx
      obtain ⟨hlo, hhi, hphys⟩ := (mem_extrudedRegion _ _ _ _ _).mp hx
      have hxFull : u ∈ extrudedRegion movie (A.lower movie) (bottom + S.initialOutsideWidth) S.initialPhysicalBase :=
        (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl.trans hlo, hEnd.symm ▸ hhi.trans_le hu, hphys⟩
      rw [hFull] at hxFull
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxFull).1,
        (mem_extrudedRegion _ _ _ _ _).mpr ⟨hlo, hhi, hPhysical hphys⟩⟩
    · intro hx
      obtain ⟨hW, hx⟩ := Finset.mem_inter.mp hx
      obtain ⟨hlo, hhi, _⟩ := (mem_extrudedRegion _ _ _ _ _).mp hx
      have hxFull : u ∈ W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie)
          (bottom + S.initialOutsideWidth) (projectedLatticeBox A movie).finsetCells :=
        Finset.mem_inter.mpr ⟨hW, (mem_extrudedRegion _ _ _ _ _).mpr
          ⟨hl.trans hlo, hEnd.symm ▸ hhi.trans_le hu, ((mem_extrudedRegion _ _ _ _ _).mp hx).2.2⟩⟩
      rw [← hFull] at hxFull
      exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hlo, hhi, ((mem_extrudedRegion _ _ _ _ _).mp hxFull).2.2⟩
  have hCapRead := restriction (A.lower movie) bottom le_rfl S.initialOutsideCut_bounds.1
  have hCapSlice : projectedRegionSlice movie (A.lower movie)
      (W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie) bottom base) = physical := by
    rw [← hCapRead]
    ext x
    exact (mem_projectedRegionSlice_extrudedRegion movie (A.lower movie) (A.lower movie) bottom physical x).trans
      (and_iff_right ⟨le_rfl, lt_add_of_pos_right _ (Int.natCast_pos.mpr hBottom)⟩)
  obtain ⟨_, _, _, hWait⟩ := hCap.wait_of_constantInventory_slice (A.lower movie)
    ⟨le_rfl, lt_add_of_pos_right _ (Int.natCast_pos.mpr hBottom)⟩ physical hCapSlice M hM
    (A.lower movie + (bottom : ℤ)) S.initialOutsideWidth (Nat.pos_of_ne_zero hZero) S.initialOutsideWidth_dvd
  have hEmpty : ((ArrayBoundary.empty P movie scale).periodicRepresentative M) = ArrayBoundary.empty P movie scale := by
    rfl
  rw [hEmpty] at hWait
  have hWaitEnd : A.lower movie + (bottom : ℤ) + (S.initialOutsideWidth : ℤ) = S.initialOutsideCut := by
    rw [S.initialOutsideWidth_cast]
    ring
  rw [restriction (A.lower movie + (bottom : ℤ)) S.initialOutsideWidth
    (by have hn := Int.natCast_nonneg bottom; omega) hWaitEnd.le] at hWait
  have hJoin := hCap.appendFinal hWait hM hPeriod
    (show (ArrayBoundary.empty P movie scale).PhaseMatched M (ArrayBoundary.empty P movie scale) from
      ⟨rfl, fun p hp => (Finset.notMem_empty p hp).elim⟩)
  have hSlabs := (extrudedRegion_append movie base (A.lower movie) bottom S.initialOutsideWidth).2
  have hReserve : (W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie) bottom base) ∪
      (W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie + (bottom : ℤ)) S.initialOutsideWidth base) =
        W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie) (bottom + S.initialOutsideWidth) base := by
    rw [← hSlabs]
    exact (Finset.inter_union_distrib_left _ _ _).symm
  rw [hReserve] at hJoin
  exact hJoin

end ScheduledMovieRealization

theorem TwoAxisCondition.exists_uniform_realizedBottomBootstrap_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ bottom : ℕ, 0 < bottom → (M : ℕ) ∣ bottom →
    ∃ g0 : ℕ, 0 < g0 ∧ bottom < g0 ∧ ∀ countBound B0 reserveWidth : ℕ,
    ∃ G L : ℕ, g0 ≤ G ∧ 0 < L ∧
    ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {top length gap maxWidth oldExpansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion a K}
      (W : ScheduledMovieRealization S) (scale : ℕ),
    W.expansion = reserveWidth → I.card ≤ countBound →
    (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    PositiveArrayStage (projectedLatticeBox A movie).finsetCells
      (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
      (W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie) (bottom + S.initialOutsideWidth)
        (projectedLatticeBox A movie).finsetCells)
      (A.lower movie) (bottom + S.initialOutsideWidth) := by
  obtain ⟨D, hD, select⟩ := hP.exists_uniform_realizedBottomCap_four movie
  refine ⟨D, hD, fun M hM hDM bottom hBottom hPeriod => ?_⟩
  obtain ⟨g0, hg0, hBottomMin, select⟩ := select M hM hDM bottom hBottom hPeriod
  refine ⟨g0, hg0, hBottomMin, fun countBound B0 reserveWidth => ?_⟩
  obtain ⟨G, L, hG, hL, compile⟩ := select countBound B0 reserveWidth
  refine ⟨G, L, hG, hL, ?_⟩
  intro ι inst A I B kind top length gap maxWidth oldExpansion a K S W scale hWidth hCount hLarge hGeom hSep hZero
  exact W.bootstrap_from_actualBottomCap hBottom hPeriod (fun R hR => hM R hR movie)
    (fun p hp => (hGeom p hp).nested)
    (compile W scale hWidth hCount hLarge hGeom hSep hZero)

end ContinuousRectangleTilings
