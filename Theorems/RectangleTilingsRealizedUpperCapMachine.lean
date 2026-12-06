import Theorems.RectangleTilingsRealizedUpperCapLookahead

/-! Run the actual cap-array machine on the augmented realized upper
cap. Its positive stage omits exactly the original realized physical
cap, and its unchanged literal outlets clear complete neighboring event
guards, including actual long run reserves. -/

set_option autoImplicit false
set_option maxHeartbeats 7000000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray
open scoped Classical

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {R : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}

structure UpperCapMachineOutput {κ : Type}
    (Y : UpperCapLookahead X R regularGuard lookWidth lookReach)
    (scale aperture arrayBound portBound : ℕ) (guard : ℤ)
    (O : κ → HalfOpenLatticeBox 3) (obstacles : Finset κ)
    (rows cols width depth side margin arrayGap machineGap n : ℕ)
    (row : Fin n → Fin rows) (col : Fin n → Fin cols) where
  machine : HalfOpenLatticeBox 3
  cell : Fin n → HalfOpenLatticeBox 3
  array : ArrayBoundary P movie scale
  channels : Finset (Site 4)
  ports : LiteralMoviePorts M movie (A.upper movie - (top : ℤ)) (aperture + (M : ℕ)) portBound false channels
  machine_size : ∀ j, machine.upper j - machine.lower j = (![rows * width, cols * width, depth] j : ℤ)
  machine_avoid : ∀ q ∈ obstacles, machine.SeparatedBy (O q) (machineGap : ℤ)
  cell_nested : ∀ q, (cell q).IsNestedIn machine
  cell_size : ∀ q j, (cell q).upper j - (cell q).lower j = (side : ℤ)
  cell_strips : ∀ q j (T : HalfOpenLatticeBox 3),
    (T = arrayGridStrip machine 0 width (row q).val ∨ T = arrayGridStrip machine 1 width (col q).val) →
    T.lower j + (margin : ℤ) ≤ (cell q).lower j ∧ (cell q).upper j + (margin : ℤ) ≤ T.upper j
  cell_pair : Pairwise fun p q => (cell p).SeparatedBy (cell q) (margin : ℤ)
  array_count : array.carriers.card ≤ arrayBound
  array_heights : ∀ p ∈ array.carriers, array.height p = top
  array_slots : array.OutputRoomSlots M machine width arrayGap
  port_width : ∀ p j, j ≠ ports.normal p → (aperture : ℤ) ≤ (ports.box p).upper j - (ports.box p).lower j
  port_pair : Pairwise fun p q => (ports.footprint p).SeparatedBy (ports.footprint q) guard
  active_clear : ∀ p q, q ∈ W.upperCapOwners →
    (ports.footprint p).SeparatedBy (projectedLatticeBox (W.physicalBox (Sum.elim id id q)) movie) space
  no_outlet_clear : ∀ p (q : ↥Y.owners), (Y.chart.collars q).count = 0 →
    (ports.footprint p).SeparatedBy (Y.chart.outer q.val) 0
  neighbor_clear : ∀ p q, q ∈ capLookaheadInventory I A B movie R.crossing true →
    (ports.footprint p).SeparatedBy (Y.guard q) (lookWidth : ℤ)
  normal_wall : ∀ p j, movie.succAbove j = ports.normal p →
    ((ports.footprint p).lower j = (projectedLatticeBox A movie).lower j ∨
      (pad : ℤ) ≤ (ports.footprint p).lower j - (projectedLatticeBox A movie).lower j) ∧
    ((ports.footprint p).upper j = (projectedLatticeBox A movie).upper j ∨
      (pad : ℤ) ≤ (projectedLatticeBox A movie).upper j - (ports.footprint p).upper j)
  stage : PositiveArrayStage (projectedLatticeBox A movie).finsetCells array (ArrayBoundary.empty P movie scale)
    ((W.wrappedPhysical ∩ extrudedRegion movie (A.upper movie - (top : ℤ)) top
      (projectedLatticeBox A movie).finsetCells) ∪ channels) (A.upper movie - (top : ℤ)) top
  transverse_guard : ∀ p j, movie.succAbove j ≠ ports.normal p →
    (projectedLatticeBox A movie).lower j + guard ≤ (ports.footprint p).lower j ∧
    (ports.footprint p).upper j + guard ≤ (projectedLatticeBox A movie).upper j
  normal_far : ∀ p j, movie.succAbove j = ports.normal p →
    (pad : ℤ) ≤ (ports.footprint p).upper j - (ports.footprint p).lower j ∧
    ((pad : ℤ) ≤ (ports.footprint p).lower j - (projectedLatticeBox A movie).lower j ∨
      (pad : ℤ) ≤ (projectedLatticeBox A movie).upper j - (ports.footprint p).upper j)

end ScheduledMovieRealization

theorem TwoAxisCondition.exists_realizedUpperCapMachine_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (floor pad : ℕ) (hPad : 0 < pad) (guard : ℤ) (hGuard : 0 ≤ guard) :
    ∃ aperture minScale capHeight : ℕ, ∃ radius : ℤ,
    0 < aperture ∧ floor ≤ aperture ∧ 0 < minScale ∧ 0 < radius ∧
    ∀ scale ≥ minScale, Nat.ModEq (M : ℕ) scale 1 →
    ∀ capCount arrayGap : ℕ, ∃ room fat arrayBound portBound : ℕ, 0 < fat ∧
    ∀ {ι κ : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S) (R : UpperCapRecodingWindow S)
      (regularGuard : ι → HalfOpenLatticeBox 3) (lookWidth lookReach capWidth : ℕ)
      (O : κ → HalfOpenLatticeBox 3) (obstacles : Finset κ)
      (obsCount rows cols width depth side margin outerMargin machineGap bound n : ℕ)
      (row : Fin n → Fin rows) (col : Fin n → Fin cols) (out : Fin n) (space : ℤ),
    2 * I.card ≤ capCount → 0 < rows → 0 < cols → 0 < width → 0 < depth →
    (M : ℕ) ∣ width → (M : ℕ) ∣ depth → 0 < side → (M : ℕ) ∣ side →
    2 * margin + side ≤ width → 2 * margin + side + n * (side + margin) ≤ depth →
    obstacles.card ≤ obsCount → room ≤ side →
    (∀ p ∈ obstacles, ∀ j, (O p).lower j ≤ (O p).upper j) →
    (∀ p ∈ obstacles, ∃ j, (O p).upper j - (O p).lower j ≤ (bound : ℤ)) →
    (row out).val = top % (M : ℕ) + 1 → (col out).val = 0 → capHeight ≤ top →
    let machineLength : Fin 3 → ℕ := ![rows * width, cols * width, depth]
    let roomFloor := capCoreMachineRoom M machineLength obsCount bound machineGap outerMargin
    let coarse := 27 * max fat roomFloor + 1
    ∀ (X : ScheduledMovieRealization.UpperCapCollars W pad coarse capWidth radius space)
      (Y : ScheduledMovieRealization.UpperCapLookahead X R regularGuard lookWidth lookReach),
    (∀ j, (coarse : ℤ) ≤ (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j) →
    (∀ j, 4 * (pad : ℤ) + (M : ℤ) ≤ (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j) →
    Nonempty (ScheduledMovieRealization.UpperCapMachineOutput Y scale aperture arrayBound portBound guard
      O obstacles rows cols width depth side margin arrayGap machineGap n row col) := by
  obtain ⟨aperture, minScale, capHeight, radius, hAperture, hFloor, hMin, hRad, compile⟩ :=
    hP.exists_mixedCapWithMachine_four M hM movie floor pad hPad guard hGuard
  refine ⟨aperture, minScale, capHeight, radius, hAperture, hFloor, hMin, hRad, ?_⟩
  intro scale hScale hScalePhase capCount arrayGap
  obtain ⟨room, fat, arrayBound, portBound, hFat, compile⟩ := compile scale hScale hScalePhase capCount arrayGap
  refine ⟨room, fat, arrayBound, portBound, hFat, ?_⟩
  intro ι κ inst A I B kind bottom top length gap countBound maxWidth expansion a K S W R regularGuard
    lookWidth lookReach capWidth O obstacles obsCount rows cols width depth side margin outerMargin machineGap bound n row col out space
    hCount hRows hCols hWidth hDepth hWidthP hDepthP hSide hSideP hWidthRoom hDepthRoom hObs hRoom hOrder hShort
    hRow hCol hHeight machineLength roomFloor coarse X Y hBase hSpan
  obtain ⟨machine, cell, array, channels, ports, hSize, hAvoid, hNest, hCellSize, hStrips, hPair,
    hArrays, hHeights, hSlots, hPortWidth, hPortPair, hPhysical, hNone, hNormalWall, hStage, hTransverse, hFar⟩ :=
    compile Y.owners (projectedLatticeBox A movie) Y.footprint (Y.card_le.trans hCount) Y.neutral
      O obstacles obsCount rows cols width depth side margin outerMargin machineGap bound n row col out
      (A.upper movie - (top : ℤ)) top space hRows hCols hWidth hDepth hWidthP hDepthP hSide hSideP hWidthRoom hDepthRoom
      hObs hRoom hOrder hShort hRow hCol hHeight Y.chart hBase hSpan
  refine ⟨{
    machine := machine
    cell := cell
    array := array
    channels := channels
    ports := ports
    machine_size := hSize
    machine_avoid := hAvoid
    cell_nested := hNest
    cell_size := hCellSize
    cell_strips := hStrips
    cell_pair := hPair
    array_count := hArrays
    array_heights := hHeights
    array_slots := hSlots
    port_width := hPortWidth
    port_pair := hPortPair
    active_clear := ?_
    no_outlet_clear := hNone
    neighbor_clear := Y.ports_clear_guard ports hStage hNone
    normal_wall := hNormalWall
    stage := Y.stage_readback array (ArrayBoundary.empty P movie scale) channels hStage
    transverse_guard := hTransverse
    normal_far := hFar }⟩
  intro p q hq
  have h := hPhysical p (.inl q) (Finset.inl_mem_disjSum.mpr hq)
  change (ports.footprint p).SeparatedBy (X.footprint q) space at h
  rw [X.owner_exact q hq] at h
  exact h

end ContinuousRectangleTilings
