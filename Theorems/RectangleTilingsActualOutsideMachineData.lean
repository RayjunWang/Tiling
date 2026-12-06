import Theorems.RectangleTilingsActualMachineOutsideInputs
import Theorems.RectangleTilingsFinishBankedMachine

/-! The actual completed outside stages hand their original sources,
retimed parked lanes, and native ownership directly to the machine. -/

set_option autoImplicit false
set_option maxHeartbeats 38000000
set_option maxRecDepth 18000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray StraightMovieBridge
open ScheduledMovieRealization (bankObstacleKeys)
open scoped Classical BigOperators

structure ActualRunClipReadback
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S) where
  key : Type
  clips : Finset key
  original : key → PeriodicMovieClip M movie
  cover : (clips.biUnion fun p => (original p).movieCells) = W.runChannels
  nested : ∀ p ∈ clips, (original p).footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells
  separated : (clips : Set key).PairwiseDisjoint fun p => (original p).movieCells

structure ActualOutsideMachineData
    {ι α β τ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M mesh : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    {events side width depth margin outer guard : ℕ}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) I
      (fun p => projectedLatticeBox (W.physicalBox p) movie) side width depth margin outer guard)
    {phase : Site 3} {keys : Finset τ} {bankSide bankGap bankMargin : ℕ}
    (bank : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
      (bankObstacleKeys I) (W.bankObstacle G.machine) bankSide bankGap bankMargin)
    {collar center : ℕ} (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    (scale arrayGap arrayCount sourceCount cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ)
    (JL : Finset α) (JR : Finset β) where
  left : ArrayBoundary P movie scale
  right : ArrayBoundary P movie scale
  leftPlace : EndpointArrayPlacement G.room false arrayGap left
  rightPlace : EndpointArrayPlacement G.room true arrayGap right
  leftCount : left.carriers.card ≤ arrayCount
  rightCount : right.carriers.card ≤ arrayCount
  sourceCount_le : JL.card + JR.card ≤ sourceCount
  originalL : α → StraightMovieBridge M movie
  parkedL : α → StraightMovieBridge M movie
  originalR : β → StraightMovieBridge M movie
  parkedR : β → StraightMovieBridge M movie
  sourceL : α → Finset (Site 4)
  sourceR : β → Finset (Site 4)
  address : α ⊕ β ↪ τ
  key_mem : ∀ p ∈ JL.disjSum JR, address p ∈ keys
  parked_in_bank : ∀ p ∈ JL.disjSum JR, let c := continuingLaneClip parkedL parkedR p
    c.footprint.IsNestedIn (bank.box (address p, c.normal))
  parked_geometry : ∀ p ∈ JL.disjSum JR, CollectorOriginalGeometry (projectedLatticeBox A movie)
    (continuingLaneClip parkedL parkedR p) cutoff minimum pad rawBound rawBound sourceGuard
  parked_rod : ∀ p ∈ JL.disjSum JR, StationaryUnaryRod (projectedLatticeBox A movie)
    (continuingLaneClip parkedL parkedR p) rodMinimum rawBound rodClearance
  normal_width : ∀ p ∈ JL.disjSum JR, let c := continuingLaneClip parkedL parkedR p
    (exteriorMinimum : ℤ) ≤ c.footprint.upper c.normal - c.footprint.lower c.normal
  normal_contact : ∀ p ∈ JL.disjSum JR, let c := continuingLaneClip parkedL parkedR p
    let base := projectedLatticeBox A movie
    c.footprint.lower c.normal = base.lower c.normal ∨ c.footprint.upper c.normal = base.upper c.normal →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ c.footprint.upper c.normal - c.footprint.lower c.normal
  original_baseL : ∀ p ∈ JL, (originalL p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells
  original_baseR : ∀ p ∈ JR, (originalR p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells
  early : ∀ p ∈ JL, (originalL p).arrival + ((originalL p).arrivalWidth : ℤ) ≤ S.time.lo ∧ (parkedL p).cut ≤ S.time.lo
  late : ∀ p ∈ JR, S.outsideStart ≤ (originalR p).outgoing.start ∧ S.outsideStart ≤ (parkedR p).arrival
  terminalL : ∀ p ∈ JL, (parkedL p).arrival = (C.cell (actualCollectorReceive parkedL p)).lower ∧
    (parkedL p).arrivalWidth ≤ (C.cell (actualCollectorReceive parkedL p)).width
  terminalR : ∀ p ∈ JR, (parkedR p).cut = (C.cell (actualCollectorEmit parkedR p)).upper ∧
    (parkedR p).outgoing.width ≤ (C.cell (actualCollectorEmit parkedR p)).width
  terminalWidthL : ∀ p ∈ JL, minimum ≤ (parkedL p).arrivalWidth ∧ (parkedL p).arrivalWidth ≤ rawBound
  terminalWidthR : ∀ p ∈ JR, minimum ≤ (parkedR p).outgoing.width ∧ (parkedR p).outgoing.width ≤ rawBound
  positiveL : ∀ p ∈ JL, ((originalL p).cells ∪ (parkedL p).cells) ⊆ A.finsetCells ∧
    FiniteRegionTiling P ((originalL p).cells ∪ (parkedL p).cells)
  positiveR : ∀ p ∈ JR, ((originalR p).cells ∪ (parkedR p).cells) ⊆ A.finsetCells ∧
    FiniteRegionTiling P ((originalR p).cells ∪ (parkedR p).cells)
  internalL : ∀ p ∈ JL, Disjoint (originalL p).cells (parkedL p).cells
  internalR : ∀ p ∈ JR, Disjoint (originalR p).cells (parkedR p).cells
  pairL : (JL : Set α).PairwiseDisjoint (fun p => (originalL p).cells ∪ (parkedL p).cells)
  pairR : (JR : Set β).PairwiseDisjoint (fun p => (originalR p).cells ∪ (parkedR p).cells)
  owned : ((JL.biUnion fun p => (originalL p).cells ∪ (parkedL p).cells) ∪
    (JR.biUnion fun p => (originalR p).cells ∪ (parkedR p).cells)) ∩ W.wrappedPhysical = W.runChannels
  stageL : let base := (projectedLatticeBox A movie).finsetCells
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) left
      ((W.wrappedPhysical ∪ JL.biUnion (fun p => (originalL p).cells ∪ (parkedL p).cells)) ∩
        extrudedRegion movie (A.lower movie) S.leftHeight base) (A.lower movie) S.leftHeight
  stageR : let base := (projectedLatticeBox A movie).finsetCells
    PositiveArrayStage base right (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∪ JR.biUnion (fun p => (originalR p).cells ∪ (parkedR p).cells)) ∩
        extrudedRegion movie S.outsideStart S.rightHeight base) S.outsideStart S.rightHeight
  sourceChargeL : ∀ p ∈ JL,
    finiteRegionCharge P (sourceL p) + finiteRegionCharge P (parkedL p).incoming.movieCells = 0
  sourceChargeR : ∀ p ∈ JR,
    finiteRegionCharge P (sourceR p) + finiteRegionCharge P (parkedR p).outgoing.movieCells = 0
  totalChargeL :
    finiteRegionCharge P ((JL.biUnion fun p => (originalL p).cells ∪ (parkedL p).cells) ∩
      extrudedRegion movie (A.lower movie) S.leftHeight (projectedLatticeBox A movie).finsetCells) =
      ∑ p ∈ JL, finiteRegionCharge P (sourceL p)
  totalChargeR :
    finiteRegionCharge P ((JR.biUnion fun p => (originalR p).cells ∪ (parkedR p).cells) ∩
      extrudedRegion movie S.outsideStart S.rightHeight (projectedLatticeBox A movie).finsetCells) =
      ∑ p ∈ JR, finiteRegionCharge P (sourceR p)

end ContinuousRectangleTilings
