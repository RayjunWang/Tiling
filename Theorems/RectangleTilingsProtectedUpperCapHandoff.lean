import Theorems.RectangleTilingsUpperCapBackwardHandoff
import Theorems.RectangleTilingsProtectedCapEventPorts

/-! The same protected cap ports clear the actual last event and short
gap. Extending the lookahead band does not introduce another guard. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.UpperCapRecodingWindow

open ProjectedArray
open scoped Classical

private theorem mem_protectedUpperCapLookahead {α : Type} (J : Finset α) (A : HalfOpenLatticeBox 4)
    (B : α → HalfOpenLatticeBox 4) (movie : Fin 4) (band : EventInterval) (p : α) :
    p ∈ capLookaheadInventory J A B movie band true ↔
      p ∈ physicalMovieBandInventory J B movie band ∧ p ∉ physicalCapInventory J A B movie true := by
  classical
  exact Finset.mem_sdiff

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}

theorem protected_lastCore_guardClear (R : UpperCapRecodingWindow S)
    (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters)
    (hDir : S.towardCollector C = false) (hWindow : R.window = S.recodingInterval C)
    (hLast : ∀ D ∈ S.clusters, D ≠ C → (S.band D).upper ≤ (S.band C).lower)
    (minimum bound clearance : ℕ) (hCap : top + 1 < minimum)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0)
    {upper portBound scale : ℕ} {U physical : Finset (Site 4)}
    (T : LiteralMoviePorts M movie (A.upper movie - (top : ℤ)) upper portBound false U)
    {input output : ArrayBoundary P movie scale} {capStart : ℤ} {capHeight : ℕ}
    (capStage : PositiveArrayStage (projectedLatticeBox A movie).finsetCells input output
      (physical ∪ U) capStart capHeight)
    (guard enclosure : ι → HalfOpenLatticeBox 3) (portClearance margin reach : ℕ) (activeReach : ℤ)
    (hActiveRaw : ∀ q ∈ physicalCapInventory I A B movie true, ∀ p,
      (T.footprint p).SeparatedBy (projectedLatticeBox (B q) movie) ((portClearance : ℤ) + activeReach))
    (hActiveGrowth : ∀ q ∈ physicalCapInventory I A B movie true, ∀ j,
      (projectedLatticeBox (B q) movie).lower j - (guard q).lower j ≤ activeReach ∧
        (guard q).upper j - (projectedLatticeBox (B q) movie).upper j ≤ activeReach)
    (hExtent : ∀ q ∈ capLookaheadInventory I A B movie (S.band C) true,
      CapLookaheadExtent M (projectedLatticeBox A movie) (projectedLatticeBox (B q) movie)
        (guard q) (enclosure q) portClearance margin reach)
    (hAbsentPorts : ∀ q ∈ capLookaheadInventory I A B movie (S.band C) true, ∀ p,
      (T.footprint p).SeparatedBy (enclosure q) 0) :
    ∀ q ∈ physicalMovieBandInventory I B movie R.crossing, ∀ p,
      (T.footprint p).SeparatedBy (guard q) (portClearance : ℤ) := by
  have hRead : capLookaheadInventory I A B movie R.crossing true =
      capLookaheadInventory I A B movie (S.band C) true := by
    rw [R.crossing_eq_reachBand C hC hDir hWindow]
    exact S.upperCapReachBand_lookahead_readback C hC hLast minimum bound clearance hCap hGeom hSep hZero
  intro q hq p
  by_cases hActive : q ∈ physicalCapInventory I A B movie true
  · exact T.clear_activeNativeGuard (portClearance : ℤ) activeReach (hActiveRaw q hActive)
      (hActiveGrowth q hActive) p
  · have hAbsent : q ∈ capLookaheadInventory I A B movie (S.band C) true := by
      rw [← hRead]
      exact (mem_protectedUpperCapLookahead I A B movie R.crossing q).mpr ⟨hq, hActive⟩
    exact T.clear_capLookahead_of_stage capStage (hExtent q hAbsent) (hAbsentPorts q hAbsent) p

theorem middle_disjoint_nativeWork (R : UpperCapRecodingWindow S)
    {upper bound portClearance : ℕ} {U : Finset (Site 4)}
    (T : LiteralMoviePorts M movie (A.upper movie - (top : ℤ)) upper bound false U)
    (guard : ι → HalfOpenLatticeBox 3)
    (hClear : ∀ q ∈ physicalMovieBandInventory I B movie R.crossing, ∀ p,
      (T.footprint p).SeparatedBy (guard q) (portClearance : ℤ)) :
    Disjoint
      (extrudedRegion movie R.crossing.lower R.crossing.width
        (Finset.univ.biUnion fun p => (T.footprint p).finsetCells))
      ((physicalMovieBandInventory I B movie R.crossing).biUnion fun q =>
        extrudedRegion movie R.crossing.lower R.crossing.width (guard q).finsetCells) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp ((mem_extrudedRegion _ _ _ _ _).mp hx).2.2
  obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hy
  have hg := ((mem_extrudedRegion _ _ _ _ _).mp hy).2.2
  exact Finset.disjoint_left.mp ((hClear q hq p).disjoint_finsetCells (Int.natCast_nonneg portClearance)) hp hg

end ContinuousRectangleTilings.UpperCapRecodingWindow
