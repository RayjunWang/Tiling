import Theorems.RectangleTilingsActualDirectionalPrepared
import Theorems.RectangleTilingsActualPriorOrdinaryAtlas

/-! The forward ordinary birth sees precisely the preceding ordinary array
rooms and the occupied slots of the fixed bank. -/
set_option autoImplicit false
set_option maxHeartbeats 11500000
set_option maxRecDepth 16500
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray LiteralCohortTags ScheduledMovieRealization
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)
  {k scale : ℕ} {held : ArrayBoundary P movie scale}
  (H : CausalOrdinaryArrayState V.grid.room false L.ordinary.mesh L.ordinary.arrayGap
    (2 * K) L.D.ordinary.arrayBound (ArrayBoundary.empty P movie scale) k held)
  {stock : PeriodicMovieClip M movie → Prop} {prior : Finset (Site 3)}
  (X : PriorBankStock V.localBank L.machine.spatial.slack stock prior)

abbrev ForwardBankSlot := ↥((Finset.univ : Finset L.BankKey).product (Finset.univ : Finset (Fin 3)))

def forwardPriorAddress (p : X.Key) : ForwardBankSlot (L := L) :=
  ⟨(X.address p, (X.parked p).normal), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩

theorem forwardPriorAddress_injective : Function.Injective (V.forwardPriorAddress X) := by
  intro p q h
  apply X.address.injective
  exact congrArg (fun s : ForwardBankSlot (L := L) => s.val.1) h

abbrev ForwardHeldActual (p : H.catalogue.Slot) : Finset (Site 3) :=
  (H.ordinary.restrictKeys (H.catalogue.template p).carriers).footprintSupport

structure ForwardPrefixAtlases where
  occupied : ForwardBankSlot (L := L) → Option (PeriodicMovieClip M movie)
  at_address : ∀ p : X.Key, occupied (V.forwardPriorAddress X p) = some (X.parked p)
  occupied_iff : ∀ s T, occupied s = some T ↔ ∃ p : X.Key, s = V.forwardPriorAddress X p ∧ T = X.parked p
  prior_read : Finset.univ.biUnion (fun s => PreselectedTransverseLanes.occupiedFootprint (occupied s)) = prior
  bank : OrdinaryStationaryAtlas (deleteAxisPalette P movie) (projectedLatticeBox A movie) 0
    L.ordinary.mesh L.ordinary.chartFat (L.machine.spatial.bankSide + 2)
    (fun s => PreselectedTransverseLanes.occupiedFootprint (occupied s)) (fun s => s.val.2)
  bank_box : bank.box = fun s => V.bank.box s.val
  stored : OrdinaryStationaryAtlas (deleteAxisPalette P movie) (projectedLatticeBox A movie) 0
    L.ordinary.mesh L.ordinary.chartFat L.storedWidth (V.ForwardHeldActual H) (fun _ => (0 : Fin 3))
  stored_box : stored.box = H.catalogue.room
  held_read : Finset.univ.biUnion (V.ForwardHeldActual H) = held.footprintSupport

theorem exists_forwardPrefixAtlases_four {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ periodFloor bankMinimum : ℕ, 0 < periodFloor ∧ 0 < bankMinimum ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), periodFloor ≤ (M : ℕ) →
    ∃ scaleMinimum : ℕ, 0 < scaleMinimum ∧ ∀ scale : ℕ, scaleMinimum ≤ scale →
    ∀ localCount : ℕ, ∃ heldGap heldDepth : ℕ,
    ∀ {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
      (L : ActualDirectionalMoviePlan U R K B0)
      {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
      {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
        (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
      {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size k : ℕ}
      (V : L.Prepared W phase clearance size) (held : ArrayBoundary P movie scale)
      (H : CausalOrdinaryArrayState V.grid.room false L.ordinary.mesh L.ordinary.arrayGap
        (2 * K) L.D.ordinary.arrayBound (ArrayBoundary.empty P movie scale) k held)
      {stock : PeriodicMovieClip M movie → Prop} {prior : Finset (Site 3)}
      (X : PriorBankStock V.localBank L.machine.spatial.slack stock prior)
      (rodMinimum rawBound rodClearance : ℕ),
    let space := projectedLatticeBox A movie
    (∀ j, (0 : Site 3) j ≡ phase j [ZMOD (L.ordinary.mesh : ℤ)]) →
    0 < L.ordinary.mesh → L.ordinary.chartFat ≤ L.ordinary.mesh → (M : ℕ) ∣ L.ordinary.mesh →
    heldGap ≤ L.ordinary.arrayGap → heldDepth ≤ L.ordinary.mesh → L.D.ordinary.arrayBound ≤ localCount →
    max L.ordinary.chartFat 1 ≤ L.machine.spatial.outerMargin → L.ordinary.mesh + 2 ≤ L.storedWidth →
    bankMinimum ≤ L.machine.spatial.bankSide → bankMinimum ≤ L.machine.spatial.slack →
    L.ordinary.chartFat ≤ L.machine.spatial.bankMargin → 0 < L.machine.spatial.bankMargin → 0 < L.rooms.laneGap →
    (M : ℕ) ∣ L.machine.spatial.bankSide → (∀ j, (bankMinimum : ℤ) ≤ space.upper j - space.lower j) →
    bankMinimum ≤ rodMinimum → bankMinimum ≤ rodClearance →
    (∀ p : X.Key, StationaryUnaryRod space (X.original p) rodMinimum rawBound rodClearance) →
    Nonempty (V.ForwardPrefixAtlases H X) := by
  obtain ⟨periodFloor, hPeriodFloor, heldMake⟩ := exists_positiveHeldRoomAtlas_of_actual_prefix hP movie
  obtain ⟨bankMinimum, hBankMinimum, bankMake⟩ := PriorBankStock.exists_uniform_ordinaryAtlas_from_prior_three hP movie
  refine ⟨periodFloor, bankMinimum, hPeriodFloor, hBankMinimum, fun M hM hMFloor => ?_⟩
  obtain ⟨scaleMinimum, hScale, heldMake⟩ := heldMake M hM hMFloor
  refine ⟨scaleMinimum, hScale, fun scale hScale localCount => ?_⟩
  obtain ⟨heldGap, heldDepth, heldMake⟩ := heldMake scale hScale localCount
  refine ⟨heldGap, heldDepth, ?_⟩
  intro U R K B0 L ι _ A I B kind top S W phase clearance size k V held H stock prior X rodMinimum rawBound rodClearance
    space hPhase hMesh hFat hMeshPeriod hHeldGap hHeldDepth hLocal hMargin hStoredWidth hBankSide hSlack hBankFat
    hBankMargin hGap hBankPeriod hWide hRodMin hRodClear hStock
  obtain ⟨occupied, hEach, hRead, hUnion, bank, hBank⟩ := bankMake M hM V.localBank L.machine.spatial.slack stock prior X
    L.ordinary.mesh L.ordinary.chartFat rodMinimum rawBound rodClearance L.bank_period_ordinary hPhase
    hBankSide hSlack hBankFat hBankMargin hGap hBankPeriod hWide hRodMin hRodClear hStock
  have hHeldMargin (p : H.catalogue.Slot) (j : Fin 3) :
      space.lower j + (max L.ordinary.chartFat 1 : ℕ) ≤ (H.catalogue.room p).lower j ∧
      (H.catalogue.room p).upper j + (max L.ordinary.chartFat 1 : ℕ) ≤ space.upper j := by
    have hg := V.grid.wall j
    have hr := V.grid.roomNested (H.catalogue.owner p) j
    have hn := H.catalogue.nested p j
    have hm := Int.ofNat_le.mpr hMargin
    dsimp only [space]
    constructor <;> omega
  obtain ⟨stored, hStored, hHeld⟩ := heldMake space 0 L.ordinary.mesh L.ordinary.chartFat L.ordinary.arrayGap
    H.catalogue.room H.catalogue.template H.ordinary (fun _ => 0) hMesh hFat hMeshPeriod hHeldGap hHeldDepth
    H.catalogue.covers.le (fun p => (H.arrays p).trans hLocal) H.catalogue.clear H.catalogue.arrayApart
    H.catalogue.width H.catalogue.grid_phase hHeldMargin H.catalogue.apart
  refine ⟨⟨occupied, hEach, hRead, hUnion, bank, hBank, stored.weakenWidth hStoredWidth, hStored, ?_⟩⟩
  rw [H.support_read, ← hHeld] <;> simp [ArrayBoundary.footprintSupport, ArrayBoundary.empty]

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
