import Theorems.RectangleTilingsActualRightOwnership
import Theorems.RectangleTilingsActualRightOutsideData
import Theorems.RectangleTilingsActualOutsideRightRetiming

/-! The last cap clip and the ordinary suffix share a single retiming.
Their original cuts, selected slots and protected-run ownership are
read from the stable positive outside construction. -/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 15000
noncomputable section

namespace ContinuousRectangleTilings

theorem OutsidePortGeometry.atFace
    {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3} {clip : PeriodicMovieClip M movie}
    {cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ}
    (G : OutsidePortGeometry A clip cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum)
    (start : ℤ) (width : ℕ) :
    OutsidePortGeometry A (clip.atFace start width) cutoff minimum pad rawBound sourceGuard
      rodMinimum rodClearance exteriorMinimum :=
  ⟨⟨G.collector.normal_positive, G.collector.short_widths, G.collector.normal_walls, G.collector.far⟩,
    ⟨G.rod.nested, G.rod.minWidth, G.rod.maxWidth, G.rod.transverse, G.rod.normal, G.rod.nonspan⟩,
    G.normal_width, G.normal_contact⟩

end ContinuousRectangleTilings

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray OutsideCellBatch StraightMovieBridge
open scoped Classical BigOperators

variable {ι τ α : Type} [DecidableEq ι] [Fintype α] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M mesh : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)
  {phase : Site 3} {keys : Finset τ} {machine : HalfOpenLatticeBox 3} {side bankGap bankMargin : ℕ}
  (bank : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
    (bankObstacleKeys I) (W.bankObstacle machine) side bankGap bankMargin)
  {start : ℤ} {centerStart centerFinish : ℤ} (C : LiteralMovieChronology centerStart centerFinish M)
  {events : ℕ} (room : MovieEndpointTag M events → HalfOpenLatticeBox 3)
  {scale arrayGap arrayCount sourceCount cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ}

structure StableRightCapLedger (start : ℤ) (α : Type) [Fintype α]
    (cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ)
    (capRuns : Finset (Site 4)) where
  key : α ↪ τ
  original : α → StraightMovieBridge M movie
  parked : α → StraightMovieBridge M movie
  source : α → Finset (Site 4)
  key_mem : ∀ p, key p ∈ keys
  nest : ∀ p, (parked p).outgoing.footprint.IsNestedIn (bank.box (key p, (parked p).outgoing.normal))
  away : ∀ p q, q ∈ keys → ∀ j, Disjoint (bank.box (q, j)).finsetCells (original p).outgoing.footprint.finsetCells
  pair : Pairwise fun p q => Disjoint (original p).cells (original q).cells
  charge : ∀ p, finiteRegionCharge P (parked p).outgoing.movieCells = finiteRegionCharge P (source p)
  original_time : ∀ p, -A.upper movie ≤ (original p).outgoing.start ∧
    (original p).arrival + ((original p).arrivalWidth : ℤ) ≤ start
  parked_start : ∀ p, -A.upper movie ≤ (parked p).outgoing.start
  parked_arrival : ∀ p, (parked p).arrival = -S.outsideStart
  inside : ∀ p, (original p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells
  positive : ∀ p, FiniteRegionTiling P (original p).cells
  geometry : ∀ p, OutsidePortGeometry (projectedLatticeBox A movie) (parked p).outgoing
    cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum
  terminal_width : ∀ p, minimum ≤ (parked p).arrivalWidth ∧ (parked p).arrivalWidth < minimum + (M : ℕ)
  ownership : (Finset.univ.biUnion fun p => ((original p).reflect 0).cells) ∩ W.wrappedPhysical = capRuns

include bank C room in
theorem exists_actualRightOutsideData_from_stable_upper_and_tail
    (hP : TwoAxisCondition P) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (T : LiteralMovieChronology start (-S.outsideStart) M)
    (D : ∀ k : Fin T.count, OutsideCellBatch T movie (projectedLatticeBox A movie).finsetCells k)
    {ports : ℕ} {address : Fin T.count × Fin ports ↪ τ}
    (cert : ∀ k, FixedBankCertificate (P := P) bank address (D k))
    {capRuns : Finset (Site 4)}
    (cap : W.StableRightCapLedger bank start α cutoff minimum pad rawBound sourceGuard rodMinimum
      rodClearance exteriorMinimum capRuns)
    (hSeparateKey : ∀ p q, cap.key p ≠ FixedBankCertificate.familyKey cert q)
    (hTailArrival : ∀ p : Key D, (parkedAt D p).arrival = -S.outsideStart)
    (hTailWidth : ∀ p : Key D, minimum ≤ (parkedAt D p).arrivalWidth ∧
      (parkedAt D p).arrivalWidth < minimum + (M : ℕ))
    (hStart : -A.upper movie ≤ start) (hFinish : start ≤ -S.outsideStart)
    (rightRuns : Finset (Site 4)) (tailOwner : Fin T.count → Finset (Site 4))
    (hTailOwner : ∀ k, (D k).channelCells ∩ reflectRegion movie 0 W.wrappedPhysical = reflectRegion movie 0 (tailOwner k))
    (hOwners : capRuns ∪ Finset.univ.biUnion tailOwner = rightRuns)
    (final : ArrayBoundary P movie scale) (placement : EndpointArrayPlacement room true arrayGap final)
    (hArrayCount : final.carriers.card ≤ arrayCount) (hSourceCount : Fintype.card (α ⊕ Key D) ≤ sourceCount)
    (hMargin : rodClearance ≤ bankMargin)
    (hRaw : minimum + (M : ℕ) ≤ rawBound)
    (stock : ∀ p : Key D, OutsidePortGeometry (projectedLatticeBox A movie) (originalAt D p).outgoing
      cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum)
    (hCenterCount : C.count = 3 * (M : ℕ)) (hCenterStart : A.lower movie ≤ centerStart)
    (hCenterWidth : ∀ k < C.count, minimum + (M : ℕ) ≤ (C.cell k).width)
    (retime : RightOutsideRetiming P M movie C (-S.outsideStart) (max cutoff minimum)) :
    (∀ (capArrivals : α → StraightMovieBridge M movie) (tailArrivals : Key D → StraightMovieBridge M movie),
      (∀ p, (capArrivals p).outgoing = (cap.parked p).outgoing) →
      (∀ p, -S.outsideStart ≤ (capArrivals p).arrival) →
      (∀ p, ((capArrivals p).cells.filter fun u => u movie < -S.outsideStart) =
        ((cap.parked p).cells.filter fun u => u movie < -S.outsideStart)) →
      (∀ p, (tailArrivals p).outgoing = (parkedAt D p).outgoing) →
      (∀ p, -S.outsideStart ≤ (tailArrivals p).arrival) →
      reflectRegion movie 0 (Finset.univ.biUnion fun p => (cap.original p).cells ∪ (capArrivals p).cells) ⊆ A.finsetCells →
      let XR := Sum.elim (fun p => (cap.original p).reflect 0) (fun p => (originalAt D p).reflect 0)
      let YR := Sum.elim (fun p => (capArrivals p).reflect 0) (fun p => (tailArrivals p).reflect 0)
      let world := Finset.univ.biUnion fun p => (XR p).cells ∪ (YR p).cells
      ∃ right : ArrayBoundary P movie scale, right.PhaseMatched M final ∧
        PositiveArrayStage (projectedLatticeBox A movie).finsetCells right (ArrayBoundary.empty P movie scale)
          ((W.wrappedPhysical ∪ world) ∩
            extrudedRegion movie S.outsideStart S.rightHeight (projectedLatticeBox A movie).finsetCells)
          S.outsideStart S.rightHeight) →
    ∃ data : W.ActualRightOutsideData bank C room (α ⊕ Key D) scale arrayGap arrayCount sourceCount cutoff minimum
      pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum rightRuns,
      (∀ p, data.address (Sum.inl p) = cap.key p) ∧
      (∀ p, data.address (Sum.inr p) = FixedBankCertificate.familyKey cert p) := by
  intro stage
  let base := projectedLatticeBox A movie
  let old := Sum.elim cap.parked (parkedAt D)
  have hOldStock (p : α ⊕ Key D) : OutsidePortGeometry base (old p).outgoing cutoff minimum pad rawBound sourceGuard
      rodMinimum rodClearance exteriorMinimum := by
    rcases p with p | p
    · exact cap.geometry p
    · exact (FixedBankCertificate.collector_retimedGeometry cert hMargin stock (parkedAt D) (fun _ => rfl) true p).2
  have hOldArrival (p : α ⊕ Key D) : (old p).arrival = -S.outsideStart := by
    rcases p with p | p
    · exact cap.parked_arrival p
    · exact hTailArrival p
  have hOldWidth (p : α ⊕ Key D) : minimum ≤ (old p).arrivalWidth ∧ (old p).arrivalWidth < minimum + (M : ℕ) := by
    rcases p with p | p
    · exact cap.terminal_width p
    · exact hTailWidth p
  obtain ⟨Y, hY, hCenter⟩ := retime old hOldArrival
    (fun p j hj => ((hOldStock p).collector.short_widths j hj).1)
    (fun p k hk => (hOldWidth p).2.le.trans (hCenterWidth k hk))
  let capY := fun p : α => Y (Sum.inl p)
  let tailY := fun p : Key D => Y (Sum.inr p)
  let YR := Sum.elim (fun p => (capY p).reflect 0) (fun p => (tailY p).reflect 0)
  have hSame : (fun p => (Y p).reflect 0) = YR := by
    funext p
    cases p <;> rfl
  have hAt (p : α ⊕ Key D) : (Y p).reflect 0 = YR p := congrFun hSame p
  have hCenter' (p : α ⊕ Key D) :
      (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧
      (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width ∧
      centerStart ≤ (YR p).outgoing.start := by
    have hp := hCenter p
    dsimp only at hp
    simpa only [hAt p, hSame] using hp
  have hCapOut (p : α) : (capY p).outgoing = (cap.parked p).outgoing := (hY (Sum.inl p)).1
  have hTailOut (p : Key D) : (tailY p).outgoing = (parkedAt D p).outgoing := (hY (Sum.inr p)).1
  have hCapArrive (p : α) : -S.outsideStart ≤ (capY p).arrival := (hY (Sum.inl p)).2.2.1
  have hTailArrive (p : Key D) : -S.outsideStart ≤ (tailY p).arrival := (hY (Sum.inr p)).2.2.1
  have hCapPositive (p : α) : FiniteRegionTiling P (cap.original p).cells ∧ FiniteRegionTiling P (capY p).cells :=
    ⟨cap.positive p, (hY (Sum.inl p)).2.2.2.1⟩
  have hCapNest (p : α) : (capY p).outgoing.footprint.IsNestedIn (bank.box (cap.key p, (capY p).outgoing.normal)) := by
    rw [hCapOut p]
    exact cap.nest p
  have hCapBounds (p : α) : -A.upper movie ≤ (capY p).outgoing.start ∧ (capY p).cut ≤ -S.outsideStart ∧
      -S.outsideStart ≤ (capY p).arrival ∧ (capY p).cut ≡ -S.outsideStart [ZMOD (M : ℤ)] := by
    have hCut : (capY p).cut = (cap.parked p).cut := by simp only [StraightMovieBridge.cut, hCapOut]
    have hAt := cap.parked_arrival p
    rw [hCut]
    refine ⟨?_, (cap.parked p).ordered.trans (le_of_eq hAt), hCapArrive p, hAt ▸ (cap.parked p).phase⟩
    rw [hCapOut p]
    exact cap.parked_start p
  have hTerminal (p : α ⊕ Key D) : minimum ≤ (YR p).outgoing.width ∧ (YR p).outgoing.width ≤ rawBound := by
    rw [← hAt p]
    change minimum ≤ (Y p).arrivalWidth ∧ (Y p).arrivalWidth ≤ rawBound
    rw [(hY p).2.1]
    exact ⟨(hOldWidth p).1, (hOldWidth p).2.le.trans hRaw⟩
  have hCapWorldInside : reflectRegion movie 0 (Finset.univ.biUnion fun p => (cap.original p).cells ∪ (capY p).cells) ⊆ A.finsetCells := by
    have hX (p : α) : ((cap.original p).reflect 0).cells ⊆ A.finsetCells := by
      apply StraightMovieBridge.cells_subset_ambientBox
      · have h := (cap.original_time p).2.trans hFinish
        change A.lower movie ≤ 0 - ((cap.original p).arrival + ((cap.original p).arrivalWidth : ℤ))
        have hLow := S.time.within.1
        have hOut : S.outsideStart = S.time.lo + (length : ℤ) := rfl
        omega
      · change 0 - (cap.original p).cut + ((cap.original p).outgoing.width : ℤ) ≤ A.upper movie
        have h := (cap.original_time p).1
        unfold StraightMovieBridge.cut
        omega
      · exact cap.inside p
    have hY' (p : α) : ((capY p).reflect 0).cells ⊆ A.finsetCells := by
      apply StraightMovieBridge.cells_subset_ambientBox
      · exact hCenterStart.trans (hCenter' (Sum.inl p)).2.2
      · change 0 - (capY p).cut + ((capY p).outgoing.width : ℤ) ≤ A.upper movie
        have h := (hCapBounds p).1
        unfold StraightMovieBridge.cut
        omega
      · exact (hCapNest p).finsetCells_subset.trans (bank.nested _ (cap.key_mem p)).finsetCells_subset
    intro u hu
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp ((mem_reflectRegion _ _ _ _).mp hu)
    rcases Finset.mem_union.mp hp with hx | hy
    · exact hX p ((StraightMovieBridge.reflect_cells _ _).symm ▸ (mem_reflectRegion _ _ _ _).mpr hx)
    · exact hY' p ((StraightMovieBridge.reflect_cells _ _).symm ▸ (mem_reflectRegion _ _ _ _).mpr hy)
  have hCapOwner : (Finset.univ.biUnion fun p => ((cap.original p).reflect 0).cells ∪ ((capY p).reflect 0).cells)
      ∩ W.wrappedPhysical = capRuns := by
    have hDis (p : α) : Disjoint ((capY p).reflect 0).cells W.wrappedPhysical :=
      W.bankBridge_avoids_actualPhysical bank (cap.key_mem p) ((capY p).reflect 0) (hCapNest p) false
    refine Eq.trans ?_ cap.ownership
    ext u
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨p, hx | hy⟩, hW⟩
      · exact ⟨⟨p, hx⟩, hW⟩
      · exact (Finset.disjoint_left.mp (hDis p) hy hW).elim
    · rintro ⟨⟨p, hp⟩, hu⟩
      exact ⟨⟨p, Or.inl hp⟩, hu⟩
  have hOwned := W.wholeRetimedRight_ownership bank T D cert cap.original capY tailY hTailOut capRuns tailOwner hCapOwner hTailOwner
  rw [hOwners] at hOwned
  exact W.exists_actualRightOutsideData_from_upper_and_tail bank C room hP hM T D cert cap.key cap.original
    capY cap.source cap.key_mem hSeparateKey hCapNest cap.away cap.pair
    (fun p => by rw [hCapOut p]; exact cap.charge p) cap.original_time hCapBounds cap.inside hCapPositive
    tailY hTailOut hTailArrive (fun p => (hY (Sum.inr p)).2.2.2.1) hStart hFinish rightRuns final placement
    hArrayCount hSourceCount hMargin stock
    (fun p => by
      change OutsidePortGeometry base ((capY p).outgoing.atFace _ _) _ _ _ _ _ _ _ _
      rw [hCapOut p]
      exact (cap.geometry p).atFace ..)
    (fun p => ⟨(hCenter' p).1, (hCenter' p).2.1⟩) hTerminal
    (fun p => hCenterStart.trans (hCenter' p).2.2) hOwned
    (stage capY tailY hCapOut hCapArrive (fun p => (hY (Sum.inl p)).2.2.2.2) hTailOut hTailArrive hCapWorldInside)

end ContinuousRectangleTilings.ScheduledMovieRealization
