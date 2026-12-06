import Theorems.RectangleTilingsParkedCollectorSpatialCatalogue
import Theorems.RectangleTilingsMachineUnaryCollectorTiming

/-! Direct central tiling from a real global parked source catalogue.
The native bounded physical rooms retain their exact restoration patch;
all source spatial facts can be read from actual fixed-parking plans. -/

set_option autoImplicit false
set_option maxHeartbeats 10000000
noncomputable section
namespace ContinuousRectangleTilings
open StraightMovieBridge
open scoped BigOperators Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {cutoff minimum capMinimum a oldBound pad physicalBound rawBound physicalCount sourceCount : ℕ}
  {kb oldFat oldClear : Fin 3 → ℕ}

theorem ParkedCollectorCenterBudget.choose_machineChronology
    (B : ParkedCollectorCenterBudget P M movie cutoff minimum capMinimum a oldBound pad physicalBound rawBound
      physicalCount sourceCount kb oldFat oldClear)
    (H leftCount rightCount slot : ℕ) (hH : (M : ℕ) ∣ H) :
    ∃ middle collar center : ℕ,
      H ≤ middle ∧ 0 < collar ∧ (M : ℕ) ∣ collar ∧ (M : ℕ) ∣ middle ∧
      leftCount * slot ≤ collar ∧ rightCount * slot ≤ collar ∧
      ∀ start : ℤ, ∃ T : MachineRecodingTiming M start H middle collar center,
        ∃ C : LiteralMovieChronology T.left.upper T.right.lower M,
          C.count = 3 * (M : ℕ) ∧ ∀ k < C.count, B.numerics.movieMinimum ≤ (C.cell k).width :=
  exists_uniform_machineUnaryCollectorTiming M H leftCount rightCount slot B.numerics.movieMinimum hH

theorem ParkedCollectorCenterBudget.tile_center_of_catalogue
    (B : ParkedCollectorCenterBudget P M movie cutoff minimum capMinimum a oldBound pad physicalBound rawBound
      physicalCount sourceCount kb oldFat oldClear)
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {ι κ υ : Type} [Fintype υ] {start finish : ℤ}
    (C : LiteralMovieChronology start finish M) (hCount : C.count = 3 * (M : ℕ))
    (A : HalfOpenLatticeBox 3) (physical : Finset (Site 3))
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) (boxes : υ → HalfOpenLatticeBox 3)
    (catalogue : CollectorSpatialCatalogue M movie A (J.disjSum K) (continuingLaneClip X Y)
      Finset.univ boxes cutoff minimum pad rawBound oldBound B.numerics.sourceGuard)
    (hAmbient : ∀ j, (B.numerics.ambientMinimum : ℤ) ≤ A.upper j - A.lower j)
    (hClock : ∀ k < C.count, B.numerics.movieMinimum ≤ (C.cell k).width)
    (hLeft : ∀ p ∈ J, (X p).arrival = (C.cell (actualCollectorReceive X p)).lower ∧
      (X p).arrivalWidth ≤ (C.cell (actualCollectorReceive X p)).width)
    (hRight : ∀ p ∈ K, (Y p).cut = (C.cell (actualCollectorEmit Y p)).upper ∧
      (Y p).outgoing.width ≤ (C.cell (actualCollectorEmit Y p)).width)
    (hLeftWidth : ∀ p ∈ J, minimum ≤ (X p).arrivalWidth ∧ (X p).arrivalWidth ≤ oldBound)
    (hRightWidth : ∀ p ∈ K, minimum ≤ (Y p).outgoing.width ∧ (Y p).outgoing.width ≤ oldBound)
    (hPhysicalCount : Fintype.card υ ≤ physicalCount) (hSources : J.card + K.card ≤ sourceCount)
    (hBoxNest : ∀ i, (boxes i).IsNestedIn A)
    (hBoxSize : ∀ i j, (B.spineMinimum : ℤ) ≤ (boxes i).upper j - (boxes i).lower j ∧
      (boxes i).upper j - (boxes i).lower j ≤ (physicalBound : ℤ))
    (hBoxWall : ∀ i j,
      ((boxes i).lower j = A.lower j ∨ (B.numerics.sourceGuard : ℤ) ≤ (boxes i).lower j - A.lower j) ∧
      ((boxes i).upper j = A.upper j ∨ (B.numerics.sourceGuard : ℤ) ≤ A.upper j - (boxes i).upper j))
    (hBoxPair : Pairwise fun i j => (boxes i).SeparatedBy (boxes j) (B.numerics.sourceGuard : ℤ))
    (hPhysicalSub : physical ⊆ Finset.univ.biUnion (fun i => (boxes i).finsetCells))
    (hPatch : FiniteRegionTiling (deleteAxisPalette P movie)
      ((Finset.univ.biUnion fun i => (boxes i).finsetCells) \ physical))
    (hCharge : finiteRegionCharge (deleteAxisPalette P movie) (A.finsetCells \ physical) = 0)
    (hCuts : ∀ p ∈ J, (X p).cut ≤ start) (hArrivals : ∀ p ∈ K, finish ≤ (Y p).arrival)
    (sourceL : ι → Finset (Site 4)) (sourceR : κ → Finset (Site 4))
    (hSource : (∑ p ∈ J, finiteRegionCharge P (sourceL p)) + (∑ p ∈ K, finiteRegionCharge P (sourceR p)) = 0)
    (hL : ∀ p ∈ J, finiteRegionCharge P (sourceL p) + finiteRegionCharge P (X p).incoming.movieCells = 0)
    (hR : ∀ p ∈ K, finiteRegionCharge P (sourceR p) + finiteRegionCharge P (Y p).outgoing.movieCells = 0) :
    let bridges := (J.biUnion fun p => (X p).cells) ∪ (K.biUnion fun p => (Y p).cells)
    let reserve := bridges.filter (fun u => start ≤ u movie ∧ u movie < finish)
    reserve ⊆ extrudedRegion movie start C.height (A.finsetCells \ physical) ∧
      FiniteRegionTiling P (extrudedRegion movie start C.height (A.finsetCells \ physical) \ reserve) := by
  have G : ParkedCollectorCenterPositions B C A physical J X K Y boxes := {
    hCount := hCount
    hAmbient := hAmbient
    hClock := hClock
    hLeft := hLeft
    hRight := hRight
    hLeftWidth := hLeftWidth
    hRightWidth := hRightWidth
    hPhysicalCount := hPhysicalCount
    hSources := hSources
    hBoxNest := hBoxNest
    hBoxSize := hBoxSize
    hBoxWall := hBoxWall
    hBoxPair := hBoxPair
    hNest := catalogue.nested
    hNormalPositive := catalogue.normal_positive
    hShort := catalogue.short_widths
    hShortWall := catalogue.short_walls
    hOwnWall := catalogue.normal_walls
    hFar := catalogue.far
    hPair := catalogue.pair
    hSourceBox := fun p hp i => catalogue.physical p hp i (Finset.mem_univ i)
    hPhysicalSub := hPhysicalSub
    hPatch := hPatch }
  exact B.tile_center hP hM C A physical J X K Y boxes G hCharge hCuts hArrivals sourceL sourceR hSource hL hR

end ContinuousRectangleTilings
