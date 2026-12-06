import Theorems.RectangleTilingsActualCausalRightBranches
import Theorems.RectangleTilingsActualRightSourceLedger
import Theorems.RectangleTilingsCausalOutsideParkedGeometry
import Theorems.RectangleTilingsBilateralOutsideStageReadback
import Theorems.RectangleTilingsEndpointArrayPlacement

/-! The actual upper prefix and backward suffix supply the complete
physical right-hand input to the central machine. -/

set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 14000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray OutsideCellBatch StraightMovieBridge
open scoped Classical BigOperators

variable {ι τ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M bankMesh : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)
  {phase : Site 3} {keys : Finset τ} {machine : HalfOpenLatticeBox 3} {side bankGap bankMargin : ℕ}
  (bank : PreselectedTransverseLanes bankMesh phase (projectedLatticeBox A movie) keys
    (bankObstacleKeys I) (W.bankObstacle machine) side bankGap bankMargin)
  {centerStart centerFinish : ℤ} (C : LiteralMovieChronology centerStart centerFinish M)
  {events : ℕ} (room : MovieEndpointTag M events → HalfOpenLatticeBox 3)

structure ActualRightOutsideData (β : Type) [Fintype β]
    (scale arrayGap arrayCount sourceCount cutoff minimum pad rawBound sourceGuard
      rodMinimum rodClearance exteriorMinimum : ℕ) (rightRuns : Finset (Site 4)) where
  right : ArrayBoundary P movie scale
  placement : EndpointArrayPlacement room true arrayGap right
  arrayCount_le : right.carriers.card ≤ arrayCount
  sourceCount_le : Fintype.card β ≤ sourceCount
  original : β → StraightMovieBridge M movie
  parked : β → StraightMovieBridge M movie
  address : β ↪ τ
  key_mem : ∀ p, address p ∈ keys
  parked_in_bank : ∀ p, let clip := (parked p).outgoing
    clip.footprint.IsNestedIn (bank.box (address p, clip.normal))
  parked_geometry : ∀ p, OutsidePortGeometry (projectedLatticeBox A movie) (parked p).outgoing
    cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum
  original_base : ∀ p, (original p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells
  late : ∀ p, S.outsideStart ≤ (original p).outgoing.start ∧ S.outsideStart ≤ (parked p).arrival
  terminal : ∀ p, (parked p).cut = (C.cell (actualCollectorEmit parked p)).upper ∧
    (parked p).outgoing.width ≤ (C.cell (actualCollectorEmit parked p)).width
  terminalWidth : ∀ p, minimum ≤ (parked p).outgoing.width ∧ (parked p).outgoing.width ≤ rawBound
  positive : ∀ p, ((original p).cells ∪ (parked p).cells) ⊆ A.finsetCells ∧
    FiniteRegionTiling P ((original p).cells ∪ (parked p).cells)
  internal : ∀ p, Disjoint (original p).cells (parked p).cells
  pair : Pairwise fun p q => Disjoint ((original p).cells ∪ (parked p).cells) ((original q).cells ∪ (parked q).cells)
  owned : ((Finset.univ : Finset β).biUnion fun p => (original p).cells ∪ (parked p).cells) ∩ W.wrappedPhysical = rightRuns
  stage : let base := (projectedLatticeBox A movie).finsetCells
    PositiveArrayStage base right (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∪ Finset.univ.biUnion (fun p => (original p).cells ∪ (parked p).cells)) ∩
        extrudedRegion movie S.outsideStart S.rightHeight base) S.outsideStart S.rightHeight
  source : β → Finset (Site 4)
  sourceCharge : ∀ p, finiteRegionCharge P (source p) + finiteRegionCharge P (parked p).outgoing.movieCells = 0
  totalCharge :
    finiteRegionCharge P ((Finset.univ.biUnion (fun p => (original p).cells ∪ (parked p).cells)) ∩
      extrudedRegion movie S.outsideStart S.rightHeight (projectedLatticeBox A movie).finsetCells) =
      ∑ p, finiteRegionCharge P (source p)

include bank C room in
theorem exists_actualRightOutsideData_from_upper_and_tail
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {α : Type} [Fintype α] {start : ℤ} (T : LiteralMovieChronology start (-S.outsideStart) M)
    (D : ∀ k : Fin T.count, OutsideCellBatch T movie (projectedLatticeBox A movie).finsetCells k)
    {ports : ℕ} {address : Fin T.count × Fin ports ↪ τ}
    (cert : ∀ k, FixedBankCertificate (P := P) bank address (D k))
    (capKey : α ↪ τ) (capX capY : α → StraightMovieBridge M movie) (capSource : α → Finset (Site 4))
    (hCapKey : ∀ p, capKey p ∈ keys)
    (hSeparateKey : ∀ p q, capKey p ≠ FixedBankCertificate.familyKey cert q)
    (hCapNest : ∀ p, (capY p).outgoing.footprint.IsNestedIn (bank.box (capKey p, (capY p).outgoing.normal)))
    (hCapAway : ∀ p q, q ∈ keys → ∀ j, Disjoint (bank.box (q, j)).finsetCells (capX p).outgoing.footprint.finsetCells)
    (hCapPair : Pairwise fun p q => Disjoint (capX p).cells (capX q).cells)
    (hCapOriginal : ∀ p, finiteRegionCharge P (capY p).outgoing.movieCells = finiteRegionCharge P (capSource p))
    (hCapX : ∀ p, -A.upper movie ≤ (capX p).outgoing.start ∧ (capX p).arrival + ((capX p).arrivalWidth : ℤ) ≤ start)
    (hCapY : ∀ p, -A.upper movie ≤ (capY p).outgoing.start ∧ (capY p).cut ≤ -S.outsideStart ∧
      -S.outsideStart ≤ (capY p).arrival ∧ (capY p).cut ≡ -S.outsideStart [ZMOD (M : ℤ)])
    (hCapInside : ∀ p, (capX p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells)
    (hCapPositive : ∀ p, FiniteRegionTiling P (capX p).cells ∧ FiniteRegionTiling P (capY p).cells)
    (Y : Key D → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (parkedAt D p).outgoing)
    (hArrive : ∀ p, -S.outsideStart ≤ (Y p).arrival)
    (hTailPositive : ∀ p, FiniteRegionTiling P (Y p).cells)
    (hStart : -A.upper movie ≤ start) (hFinish : start ≤ -S.outsideStart)
    {scale arrayGap arrayCount sourceCount cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ}
    (rightRuns : Finset (Site 4)) (final : ArrayBoundary P movie scale)
    (placement : EndpointArrayPlacement room true arrayGap final)
    (hArrayCount : final.carriers.card ≤ arrayCount) (hSourceCount : Fintype.card (α ⊕ Key D) ≤ sourceCount)
    (hMargin : rodClearance ≤ bankMargin)
    (stock : ∀ p : Key D, OutsidePortGeometry (projectedLatticeBox A movie) (originalAt D p).outgoing
      cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum)
    (capStock : ∀ p, OutsidePortGeometry (projectedLatticeBox A movie) ((capY p).reflect 0).outgoing
      cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum) :
    let XR := Sum.elim (fun p => (capX p).reflect 0) (fun p => (originalAt D p).reflect 0)
    let YR := Sum.elim (fun p => (capY p).reflect 0) (fun p => (Y p).reflect 0)
    let world := Finset.univ.biUnion fun p => (XR p).cells ∪ (YR p).cells
    (∀ p, (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧ (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width) →
    (∀ p, minimum ≤ (YR p).outgoing.width ∧ (YR p).outgoing.width ≤ rawBound) →
    (∀ p, A.lower movie ≤ (YR p).outgoing.start) →
    world ∩ W.wrappedPhysical = rightRuns →
    (∃ right : ArrayBoundary P movie scale, right.PhaseMatched M final ∧
      PositiveArrayStage (projectedLatticeBox A movie).finsetCells right (ArrayBoundary.empty P movie scale)
        ((W.wrappedPhysical ∪ world) ∩ extrudedRegion movie S.outsideStart S.rightHeight (projectedLatticeBox A movie).finsetCells)
        S.outsideStart S.rightHeight) →
    ∃ data : W.ActualRightOutsideData bank C room (α ⊕ Key D) scale arrayGap arrayCount sourceCount cutoff minimum
      pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum rightRuns,
      (∀ p, data.address (Sum.inl p) = capKey p) ∧
      (∀ p, data.address (Sum.inr p) = FixedBankCertificate.familyKey cert p) := by
  intro XR YR world hTerminal hTerminalWidth hYStart hOwner hStage
  let family := (Finset.univ : Finset α).disjSum (Finset.univ : Finset (Key D))
  have hFamily : family = Finset.univ := by ext p; cases p <;> simp [family]
  let X := Sum.elim capX (originalAt D)
  let Q := Sum.elim capY Y
  let source := Sum.elim (fun p => reflectRegion movie 0 (capSource p))
    (fun p => reflectRegion movie 0 (originalAt D p).outgoing.movieCells)
  let key := Sum.elim capKey (FixedBankCertificate.familyKey cert)
  let address : (α ⊕ Key D) ↪ τ := ⟨key, by
    intro p q h
    rcases p with p | p <;> rcases q with q | q
    · exact congrArg Sum.inl (capKey.injective h)
    · exact (hSeparateKey p q h).elim
    · exact (hSeparateKey q p h.symm).elim
    · exact congrArg Sum.inr ((FixedBankCertificate.familyKey cert).injective h)⟩
  obtain ⟨hLedger, hPair, hTotal⟩ := S.actualRightSourceLedger bank T D cert Finset.univ capKey capX capY capSource
    (fun p _ => hCapKey p) (fun p _ => hSeparateKey p) (fun p _ => hCapNest p) (fun p _ => hCapAway p)
    (fun _ _ _ _ h => hCapPair h) (fun p _ => hCapOriginal p) (fun p _ => hCapX p) (fun p _ => hCapY p)
    (fun p _ => hCapInside p) (fun p _ => hCapPositive p) Y hOut hArrive hTailPositive hStart hFinish hP hM
  have hBank (p : α ⊕ Key D) : let clip := (YR p).outgoing
      clip.footprint.IsNestedIn (bank.box (address p, clip.normal)) ∧
      OutsidePortGeometry (projectedLatticeBox A movie) clip cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum := by
    rcases p with p | p
    · exact ⟨hCapNest p, capStock p⟩
    · exact FixedBankCertificate.collector_retimedGeometry cert hMargin stock Y hOut false p
  have hKey (p : α ⊕ Key D) : address p ∈ keys := by
    rcases p with p | p
    · exact hCapKey p
    · exact (cert p.1).key_mem p.2
  have hAway (p : α ⊕ Key D) (q : τ) (hq : q ∈ keys) (j : Fin 3) :
      Disjoint (bank.box (q, j)).finsetCells (X p).outgoing.footprint.finsetCells := by
    rcases p with p | p
    · exact hCapAway p q hq j
    · exact (cert p.1).original_avoids_bank p.2 q hq j
  have hXBase (p : α ⊕ Key D) : (XR p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells := by
    rcases p with p | p
    · exact hCapInside p
    · exact (cert p.1).original_inside p.2
  have hRawFoot (p : α ⊕ Key D) : (X p).outgoing.footprint = (XR p).outgoing.footprint := by cases p <;> rfl
  have hYBase (p : α ⊕ Key D) : (YR p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells :=
    (hBank p).1.finsetCells_subset.trans (bank.nested (address p, (YR p).outgoing.normal) (hKey p)).finsetCells_subset
  have hXEnd (p : α ⊕ Key D) : (XR p).arrival + ((XR p).arrivalWidth : ℤ) ≤ A.upper movie := by
    have h : -A.upper movie ≤ (X p).outgoing.start := by
      rcases p with p | p
      · exact (hCapX p).1
      · exact ((hStart.trans (T.cell_bounds p.1.isLt).1).trans ((D p.1).original_start p.2))
    have he : XR p = (X p).reflect 0 := by cases p <;> rfl
    rw [he]
    change 0 - (X p).cut + ((X p).outgoing.width : ℤ) ≤ A.upper movie
    unfold StraightMovieBridge.cut
    omega
  have hYEnd (p : α ⊕ Key D) : (YR p).arrival + ((YR p).arrivalWidth : ℤ) ≤ A.upper movie := by
    have h : -A.upper movie ≤ (Q p).outgoing.start := by
      rcases p with p | p
      · exact (hCapY p).1
      · change -A.upper movie ≤ (Y p).outgoing.start
        rw [hOut p]
        exact (hStart.trans (T.cell_bounds p.1.isLt).1).trans ((D p.1).parked_start p.2)
    have he : YR p = (Q p).reflect 0 := by cases p <;> rfl
    rw [he]
    change 0 - (Q p).cut + ((Q p).outgoing.width : ℤ) ≤ A.upper movie
    unfold StraightMovieBridge.cut
    omega
  obtain ⟨right, hPhase, hRight⟩ := hStage
  have hAll (p : α ⊕ Key D) : p ∈ (Finset.univ : Finset α).disjSum (Finset.univ : Finset (Key D)) := by
    change p ∈ family
    rw [hFamily]
    exact Finset.mem_univ p
  have hLow : A.lower movie ≤ S.outsideStart := by
    have h := S.time.within.1
    unfold ScheduledDirectionalMovie.outsideStart
    omega
  refine ⟨{
    right := right
    placement := placement.transfer (ArrayBoundary.phaseMatched_symm hPhase)
    arrayCount_le := by rw [hPhase.1]; exact hArrayCount
    sourceCount_le := hSourceCount
    original := XR
    parked := YR
    address := address
    key_mem := hKey
    parked_in_bank := fun p => (hBank p).1
    parked_geometry := fun p => (hBank p).2
    original_base := hXBase
    late := fun p => ⟨(hLedger p (hAll p)).1, (hLedger p (hAll p)).2.1⟩
    terminal := hTerminal
    terminalWidth := hTerminalWidth
    positive := fun p => ⟨Finset.union_subset ((XR p).cells_subset_ambientBox A
      (hLow.trans (hLedger p (hAll p)).1) (hXEnd p) (hXBase p))
      ((YR p).cells_subset_ambientBox A (hYStart p) (hYEnd p) (hYBase p)), (hLedger p (hAll p)).2.2.1⟩
    internal := fun p => (XR p).disjoint_of_lane_disjoint (YR p)
      ((hRawFoot p) ▸
        (hAway p (address p) (hKey p) (YR p).outgoing.normal).symm.mono_right (hBank p).1.finsetCells_subset)
    pair := fun p q hn => hPair (hAll p) (hAll q) hn
    owned := hOwner
    stage := hRight
    source := source
    sourceCharge := fun p => (hLedger p (hAll p)).2.2.2
    totalCharge := ?_ }, fun _ => rfl, fun _ => rfl⟩
  change finiteRegionCharge P (world ∩ _) = ∑ p, finiteRegionCharge P (source p)
  have hTotal' : finiteRegionCharge P ((family.biUnion fun p => (XR p).cells ∪ (YR p).cells) ∩
      extrudedRegion movie S.outsideStart S.rightHeight (projectedLatticeBox A movie).finsetCells) =
      ∑ p ∈ family, finiteRegionCharge P (source p) := hTotal
  rwa [hFamily] at hTotal'

end ContinuousRectangleTilings.ScheduledMovieRealization
