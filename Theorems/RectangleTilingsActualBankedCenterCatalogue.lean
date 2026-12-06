import Theorems.RectangleTilingsActualCenterSourceCharge
import Theorems.RectangleTilingsActualMovieBank

/-! The collector reads its external channels from the actual fine bank
and both machine faces from the same registered bilateral parking plan. -/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

namespace ContinuousRectangleTilings

/-- The actual shared terminal minimum may also have to meet the cap and
unary collar bounds. Strengthening it leaves the center budget intact. -/
def ParkedCollectorCenterBudget.raiseMinimum
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {cutoff minimum capMinimum a oldBound pad physicalBound rawBound physicalCount sourceCount : ℕ}
    {kb oldFat oldClear : Fin 3 → ℕ}
    (B : ParkedCollectorCenterBudget P M movie cutoff minimum capMinimum a oldBound pad
      physicalBound rawBound physicalCount sourceCount kb oldFat oldClear)
    (larger : ℕ) (h : minimum ≤ larger) :
    ParkedCollectorCenterBudget P M movie cutoff larger capMinimum a oldBound pad
      physicalBound rawBound physicalCount sourceCount kb oldFat oldClear where
  spineMinimum := B.spineMinimum
  spine_le := B.spine_le.trans h
  cutoff_period := B.cutoff_period
  cap_pad := B.cap_pad
  compiler := B.compiler
  fat := B.fat
  clear := B.clear
  late_positive := B.late_positive
  budget := B.budget
  numerics := B.numerics
  target := fun axis R stationary ports G hZero =>
    B.target axis R stationary ports
      { G with old_width := fun p j hj =>
          ⟨(Int.ofNat_le.mpr h).trans (G.old_width p j hj).1, (G.old_width p j hj).2⟩ } hZero

end ContinuousRectangleTilings

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray StraightMovieBridge
open scoped Classical

theorem literal_banked_center_catalogues
    {ι τ κ α β : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M mesh : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    {events : ℕ} {Q : Finset κ} {old : κ → HalfOpenLatticeBox 3}
    {side width depth insideMargin outsideMargin gridGuard : ℕ}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) Q old
      side width depth insideMargin outsideMargin gridGuard)
    {scale collar center : ℕ} {L R : ArrayBoundary P movie scale}
    (X : FixedOutsideSplitArrayMachine P M movie scale G.machine L R S.time.lo H middle)
    (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (J : Finset α) (YL : α → StraightMovieBridge M movie)
    (E : Finset β) (YR : β → StraightMovieBridge M movie)
    {phase : Site 3} {keys : Finset τ} {bankSide bankGap bankMargin : ℕ}
    (bank : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
      (bankObstacleKeys I) (W.bankObstacle G.machine) bankSide bankGap bankMargin)
    (key : α ⊕ β ↪ τ)
    (hKeys : ∀ p ∈ J.disjSum E, key p ∈ keys)
    (hAddress : ∀ p ∈ J.disjSum E, (continuingLaneClip YL YR p).footprint.IsNestedIn
      (bank.box (key p, (continuingLaneClip YL YR p).normal)))
    {lw rw lb rb minWidth parkGap parkMargin slotNeed : ℕ}
    (SL : LiteralMoviePorts M movie (S.time.lo + (H : ℤ)) lw lb true X.forward)
    (SR : LiteralMoviePorts M movie (S.time.lo + ((H + middle : ℕ) : ℤ)) rw rb false X.backward)
    (plan : BilateralMachineUnaryParking (P := P) T SL SR (projectedLatticeBox A movie)
      ((bankObstacleKeys I).disjSum (J.disjSum E))
      (Sum.elim (W.bankObstacle G.machine) (fun p => (continuingLaneClip YL YR p).footprint))
      parkGap parkMargin minWidth slotNeed)
    (cutoff minimum pad rawBound oldBound guard sourceMinimum : ℕ)
    (hOriginal : ∀ p ∈ J.disjSum E,
      CollectorOriginalGeometry (projectedLatticeBox A movie) (continuingLaneClip YL YR p)
        cutoff minimum pad rawBound oldBound guard)
    (hBankGap : guard ≤ bankGap) (hBankMargin : guard ≤ bankMargin)
    (hGap : guard ≤ parkGap) (hMargin : guard ≤ parkMargin)
    (hEarly : max cutoff (pad + (M : ℕ)) ≤ outsideMargin)
    (hFloor : max cutoff minimum ≤ sourceMinimum)
    (hUpperL : lw ≤ min rawBound oldBound) (hUpperR : rw ≤ min rawBound oldBound)
    (hWidthsL : ∀ p j, j ≠ SL.normal p → (sourceMinimum : ℤ) ≤ (SL.box p).upper j - (SL.box p).lower j)
    (hWidthsR : ∀ p j, j ≠ SR.normal p → (sourceMinimum : ℤ) ≤ (SR.box p).upper j - (SR.box p).lower j)
    (hAmbient : ∀ j, ((max (((M : ℕ) + 1) * width) depth + guard + guard : ℕ) : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j) :
    let registry := bankObstacleKeys I
    let obs := W.bankObstacle G.machine
    CollectorSpatialCatalogue M movie (projectedLatticeBox A movie)
      (J.disjSum E) (continuingLaneClip YL YR) registry obs cutoff minimum pad rawBound oldBound guard ∧
    CollectorSpatialCatalogue M movie (projectedLatticeBox A movie)
      ((Finset.univ : Finset (Fin SL.count)).disjSum (Finset.univ : Finset (Fin SR.count)))
      (Sum.elim plan.left.parked plan.right.parked)
      (registry.disjSum (J.disjSum E)) (Sum.elim obs (fun p => (continuingLaneClip YL YR p).footprint))
      cutoff minimum pad rawBound oldBound guard := by
  intro registry obs
  have hOutside := bank.collector_spatialCatalogue_of_nested (J.disjSum E) key (continuingLaneClip YL YR)
    cutoff minimum pad rawBound oldBound guard hBankGap hBankMargin hKeys hAddress hOriginal
  obtain ⟨hLocalL, hLocalR, hCross⟩ := plan.collector_faceCatalogues G X T SL SR
    (registry.disjSum (J.disjSum E)) (Sum.elim obs (fun p => (continuingLaneClip YL YR p).footprint))
    parkGap parkMargin minWidth slotNeed cutoff minimum pad rawBound oldBound guard sourceMinimum hGap hMargin
    hEarly hFloor hUpperL hUpperR hWidthsL hWidthsR hAmbient
  exact ⟨hOutside, hLocalL.disjSum hLocalR (fun p _ q _ => hCross p q)⟩

theorem actual_movieBank_center_registry
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    {scale : ℕ} {L R : ArrayBoundary P movie scale} {room : HalfOpenLatticeBox 3}
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
    {sourceWidth exportBound trackSpace trackCount : ℕ} {portGuard : ℤ}
    (hMachine : GuardedExactArrayMachineData X sourceWidth exportBound trackSpace trackCount portGuard)
    (hNested : ∀ p ∈ I, (B p).IsNestedIn A) (hRoom : room.IsNestedIn (projectedLatticeBox A movie)) :
    let registry := bankObstacleKeys I
    let obs := W.bankObstacle room
    (∃ q ∈ registry, room = obs q) ∧
    (∀ p ∈ S.time.active, ∃ q ∈ registry, (projectedLatticeBox (B p) movie).IsNestedIn (obs q)) ∧
    (∀ p ∈ X.parts.middleInput.carriers, ∃ q ∈ registry,
      (arrayFootprint movie (X.parts.middleInput.atom p) scale).IsNestedIn (obs q)) := by
  intro registry obs
  have hRoomKey : Sum.inr () ∈ registry :=
    Finset.inr_mem_disjSum.mpr (Finset.mem_singleton_self ())
  refine ⟨⟨Sum.inr (), hRoomKey, rfl⟩, ?_, ?_⟩
  · intro p hp
    have hi := S.time.active_subset hp
    refine ⟨Sum.inl p, Finset.inl_mem_disjSum.mpr hi, ?_⟩
    change (projectedLatticeBox (B p) movie).IsNestedIn (projectedLatticeBox (W.physicalBox p) movie)
    rw [W.physicalBox_eq_native p (S.time.active_nonrun p hp)]
    intro j
    exact ⟨le_rfl, (hNested p hi (movie.succAbove j)).2.1, le_rfl⟩
  · intro p hp
    refine ⟨Sum.inr (), hRoomKey, ?_⟩
    intro j
    obtain ⟨hl, hu⟩ := (hMachine.2.1 p hp).2 j
    have hn := Int.natCast_nonneg trackSpace
    have hm := (hRoom j).2.1
    change room.lower j + (trackSpace : ℤ) ≤ (arrayFootprint movie (X.parts.middleInput.atom p) scale).lower j at hl
    change (arrayFootprint movie (X.parts.middleInput.atom p) scale).upper j + (trackSpace : ℤ) ≤ room.upper j at hu
    change room.lower j ≤ (arrayFootprint movie (X.parts.middleInput.atom p) scale).lower j ∧
      (arrayFootprint movie (X.parts.middleInput.atom p) scale).lower j ≤
        (arrayFootprint movie (X.parts.middleInput.atom p) scale).upper j ∧
      (arrayFootprint movie (X.parts.middleInput.atom p) scale).upper j ≤ room.upper j
    refine ⟨by omega, ?_, by omega⟩
    apply sub_nonneg.mp
    rw [arrayFootprint_width]
    positivity

end ContinuousRectangleTilings.ScheduledMovieRealization
