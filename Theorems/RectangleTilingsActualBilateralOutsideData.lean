import Theorems.RectangleTilingsActualLeftOutsideData
import Theorems.RectangleTilingsActualRightOutsideData
import Theorems.RectangleTilingsActualOutsideMachineData

/-! The two certified outside histories use their original bank addresses
and together own exactly the run channels of the one realized movie. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray StraightMovieBridge
open scoped Classical

def actualOutsideMachineData_of_sides
    {ι α β τ : Type} [DecidableEq ι] [Fintype α] [Fintype β]
    {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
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
    {scale arrayGap arrayCount sourceCount leftCount rightCount cutoff minimum pad rawBound sourceGuard
      rodMinimum rodClearance exteriorMinimum : ℕ}
    {leftRuns rightRuns : Finset (Site 4)}
    (L : W.ActualLeftOutsideData bank C G.room α scale arrayGap arrayCount leftCount cutoff minimum pad
      rawBound sourceGuard rodMinimum rodClearance exteriorMinimum leftRuns)
    (R : W.ActualRightOutsideData bank C G.room β scale arrayGap arrayCount rightCount cutoff minimum pad
      rawBound sourceGuard rodMinimum rodClearance exteriorMinimum rightRuns)
    (hAddress : ∀ p q, L.address p ≠ R.address q)
    (hCount : Fintype.card α + Fintype.card β ≤ sourceCount)
    (hOwned : leftRuns ∪ rightRuns = W.runChannels) :
    ActualOutsideMachineData W G bank T C scale arrayGap arrayCount sourceCount cutoff minimum pad rawBound sourceGuard
      rodMinimum rodClearance exteriorMinimum (Finset.univ : Finset α) (Finset.univ : Finset β) := by
  let address : α ⊕ β ↪ τ :=
    ⟨Sum.elim L.address R.address, by
      rintro (p | p) (q | q) h
      · exact congrArg Sum.inl (L.address.injective h)
      · exact (hAddress p q h).elim
      · exact (hAddress q p h.symm).elim
      · exact congrArg Sum.inr (R.address.injective h)⟩
  exact {
    left := L.left
    right := R.right
    leftPlace := L.placement
    rightPlace := R.placement
    leftCount := L.arrayCount_le
    rightCount := R.arrayCount_le
    sourceCount_le := hCount
    originalL := L.original
    parkedL := L.parked
    originalR := R.original
    parkedR := R.parked
    sourceL := fun p => (L.original p).outgoing.movieCells
    sourceR := R.source
    address := address
    key_mem := fun p _ => by
      cases p with
      | inl q => exact L.key_mem q
      | inr q => exact R.key_mem q
    parked_in_bank := fun p _ => by
      cases p with
      | inl q => exact L.parked_in_bank q
      | inr q => exact R.parked_in_bank q
    parked_geometry := fun p _ => by
      cases p with
      | inl q => exact (L.parked_geometry q).collector
      | inr q => exact (R.parked_geometry q).collector
    parked_rod := fun p _ => by
      cases p with
      | inl q => exact (L.parked_geometry q).rod
      | inr q => exact (R.parked_geometry q).rod
    normal_width := fun p _ => by
      cases p with
      | inl q => exact (L.parked_geometry q).normal_width
      | inr q => exact (R.parked_geometry q).normal_width
    normal_contact := fun p _ => by
      cases p with
      | inl q => exact (L.parked_geometry q).normal_contact
      | inr q => exact (R.parked_geometry q).normal_contact
    original_baseL := fun p _ => L.original_base p
    original_baseR := fun p _ => R.original_base p
    early := fun p _ => L.early p
    late := fun p _ => R.late p
    terminalL := fun p _ => L.terminal p
    terminalR := fun p _ => R.terminal p
    terminalWidthL := fun p _ => L.terminalWidth p
    terminalWidthR := fun p _ => R.terminalWidth p
    positiveL := fun p _ => L.positive p
    positiveR := fun p _ => R.positive p
    internalL := fun p _ => L.internal p
    internalR := fun p _ => R.internal p
    pairL := fun _ _ _ _ h => L.pair h
    pairR := fun _ _ _ _ h => R.pair h
    owned := by
      rw [Finset.union_inter_distrib_right, L.owned, R.owned]
      exact hOwned
    stageL := L.stage
    stageR := R.stage
    sourceChargeL := fun p _ => L.sourceCharge p
    sourceChargeR := fun p _ => R.sourceCharge p
    totalChargeL := L.totalCharge
    totalChargeR := R.totalCharge }

end ContinuousRectangleTilings.ScheduledMovieRealization
