import Theorems.RectangleTilingsScheduledBottomCap
import Theorems.RectangleTilingsScheduledMovieRealization

/-! The periodic lower cap fills around the actual oriented run
wrappers, using exactly the same reserves as the rest of the movie. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem ScheduledMovieRealization.wrappedPhysical_eq_footprintBox
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S) :
    W.wrappedPhysical = I.biUnion (fun p => (scheduledMovieFootprintBox W.runFootprint p).finsetCells) := by
  unfold ScheduledMovieRealization.wrappedPhysical
  apply Finset.biUnion_congr rfl
  intro p _
  unfold ScheduledMovieRealization.physicalBox scheduledMovieFootprintBox
  split_ifs <;> rfl

theorem TwoAxisCondition.exists_uniform_realizedBottomCap_four {P : Finset (Box 4)}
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
    let base := (projectedLatticeBox A movie).finsetCells
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
      (W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie) bottom base) (A.lower movie) bottom := by
  obtain ⟨D, hD, choose⟩ := hP.exists_uniform_scheduledBottomCap_of_footprints_four movie
  refine ⟨D, hD, fun M hM hMD bottom hPositive hPeriod => ?_⟩
  obtain ⟨g0, hg0, hBot, choose⟩ := choose M hM hMD bottom hPositive hPeriod
  refine ⟨g0, hg0, hBot, fun countBound B0 reserveWidth => ?_⟩
  obtain ⟨G, L, hG, hL, fill⟩ := choose countBound B0 reserveWidth
  refine ⟨G, L, hG, hL, ?_⟩
  intro ι inst A I B kind top length gap maxWidth oldExpansion a K S W scale hWidth hCount hRoom hHole hSep hZero base
  have hBand (p : PhysicalRunIndex I kind) :
      A.lower movie + (bottom : ℤ) ≤ (S.band (S.assign p)).lower ∧
        (S.band (S.assign p)).upper ≤ A.upper movie - (top : ℤ) := by
    have hp : S.assign p ∈ S.clusters := by
      rw [← S.order_cover, List.mem_toFinset]
      exact S.assigned p
    have hb := S.band_bounds (S.assign p) hp
    exact ⟨hb.1, hb.2.2.1⟩
  let footprint (p : PhysicalRunIndex I kind) :
      ScheduledRunFootprint A (B p.val) movie (physicalRunAxis p).val M bottom top reserveWidth (S.band (S.assign p)) :=
    hWidth ▸ W.runFootprint p
  have he : I.biUnion (fun p => (scheduledMovieFootprintBox footprint p).finsetCells) = W.wrappedPhysical := by
    rw [W.wrappedPhysical_eq_footprintBox]
    apply Finset.biUnion_congr rfl
    intro p _
    unfold scheduledMovieFootprintBox
    split_ifs with hp
    · have hPack (r : PhysicalRunIndex I kind) : (footprint r).reserve = (W.runFootprint r).reserve := by
        cases hWidth
        rfl
      rw [hPack]
    · rfl
  have h := fill I A B kind S.assign S.band top scale footprint hCount hRoom hHole hSep hZero hBand
  rw [he] at h
  exact h

end ContinuousRectangleTilings
