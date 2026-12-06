import Theorems.RectangleTilingsMiddleCollectorNumericalReadback

/-! Instantiate every middle seed from true common source positions and
the original chronology. Numerical fields, active source masks, terminal
time/face bounds, period minima and registry guards are derived here. -/

set_option autoImplicit false
set_option maxHeartbeats 20000000
noncomputable section
namespace ContinuousRectangleTilings
open StraightMovieBridge
open scoped Classical

theorem MiddleCollectorNumerics.exists_seed_of_positions
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {cutoff oldBound pad physicalBound rawBound physicalCount sourceCount spineMinimum capMinimum : ℕ}
    {cellSize meshSize oldClear : Fin 3 → ℕ}
    (N : MiddleCollectorNumerics P M movie cutoff oldBound pad physicalBound rawBound physicalCount
      sourceCount spineMinimum capMinimum cellSize meshSize oldClear)
    (hCutM : cutoff ≤ (M : ℕ)) (hPad : capMinimum ≤ pad) (hCell : ∀ axis, 0 < cellSize axis)
    {ι κ υ : Type} [Fintype υ] {start finish : ℤ}
    (C : LiteralMovieChronology start finish M) (hCount : C.count = 3 * (M : ℕ))
    (A : HalfOpenLatticeBox 3) (physical : Finset (Site 3))
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) (boxes : υ → HalfOpenLatticeBox 3)
    (minimum : ℕ)
    (hAmbient : ∀ j, (N.ambientMinimum : ℤ) ≤ A.upper j - A.lower j)
    (hClock : ∀ k < C.count, N.movieMinimum ≤ (C.cell k).width)
    (hLeft : ∀ p ∈ J, (X p).arrival = (C.cell (actualCollectorReceive X p)).lower ∧
      (X p).arrivalWidth ≤ (C.cell (actualCollectorReceive X p)).width)
    (hRight : ∀ p ∈ K, (Y p).cut = (C.cell (actualCollectorEmit Y p)).upper ∧
      (Y p).outgoing.width ≤ (C.cell (actualCollectorEmit Y p)).width)
    (hLeftWidth : ∀ p ∈ J, minimum ≤ (X p).arrivalWidth ∧ (X p).arrivalWidth ≤ oldBound)
    (hRightWidth : ∀ p ∈ K, minimum ≤ (Y p).outgoing.width ∧ (Y p).outgoing.width ≤ oldBound)
    (hPhysicalCount : Fintype.card υ ≤ physicalCount) (hSources : J.card + K.card ≤ sourceCount)
    (hBoxNest : ∀ i, (boxes i).IsNestedIn A)
    (hBoxSize : ∀ i j, (spineMinimum : ℤ) ≤ (boxes i).upper j - (boxes i).lower j ∧
      (boxes i).upper j - (boxes i).lower j ≤ (physicalBound : ℤ))
    (hBoxWall : ∀ i j,
      ((boxes i).lower j = A.lower j ∨ (N.sourceGuard : ℤ) ≤ (boxes i).lower j - A.lower j) ∧
      ((boxes i).upper j = A.upper j ∨ (N.sourceGuard : ℤ) ≤ A.upper j - (boxes i).upper j))
    (hBoxPair : Pairwise fun i j => (boxes i).SeparatedBy (boxes j) (N.sourceGuard : ℤ))
    (hNest : ∀ p ∈ J.disjSum K, (continuingLaneClip X Y p).footprint.IsNestedIn A)
    (hNormalPositive : ∀ p ∈ J.disjSum K,
      (continuingLaneClip X Y p).footprint.lower (continuingLaneClip X Y p).normal <
        (continuingLaneClip X Y p).footprint.upper (continuingLaneClip X Y p).normal)
    (hShort : ∀ p ∈ J.disjSum K, ∀ j ≠ (continuingLaneClip X Y p).normal,
      ((max cutoff minimum : ℕ) : ℤ) ≤ (continuingLaneClip X Y p).footprint.upper j -
        (continuingLaneClip X Y p).footprint.lower j ∧
      (continuingLaneClip X Y p).footprint.upper j - (continuingLaneClip X Y p).footprint.lower j ≤
        ((min rawBound oldBound : ℕ) : ℤ))
    (hShortWall : ∀ p ∈ J.disjSum K, ∀ j ≠ (continuingLaneClip X Y p).normal,
      (N.sourceGuard : ℤ) ≤ (continuingLaneClip X Y p).footprint.lower j - A.lower j ∧
      (N.sourceGuard : ℤ) ≤ A.upper j - (continuingLaneClip X Y p).footprint.upper j)
    (hOwnWall : ∀ p ∈ J.disjSum K,
      ((continuingLaneClip X Y p).footprint.lower (continuingLaneClip X Y p).normal = A.lower (continuingLaneClip X Y p).normal ∨
        ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤
          (continuingLaneClip X Y p).footprint.lower (continuingLaneClip X Y p).normal - A.lower (continuingLaneClip X Y p).normal) ∧
      ((continuingLaneClip X Y p).footprint.upper (continuingLaneClip X Y p).normal = A.upper (continuingLaneClip X Y p).normal ∨
        ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤
          A.upper (continuingLaneClip X Y p).normal - (continuingLaneClip X Y p).footprint.upper (continuingLaneClip X Y p).normal))
    (hFar : ∀ p ∈ J.disjSum K,
      (N.sourceGuard : ℤ) ≤ (continuingLaneClip X Y p).footprint.lower (continuingLaneClip X Y p).normal - A.lower (continuingLaneClip X Y p).normal ∨
      (N.sourceGuard : ℤ) ≤ A.upper (continuingLaneClip X Y p).normal - (continuingLaneClip X Y p).footprint.upper (continuingLaneClip X Y p).normal)
    (hPair : (J.disjSum K : Set (ι ⊕ κ)).Pairwise fun p q =>
      (continuingLaneClip X Y p).footprint.SeparatedBy (continuingLaneClip X Y q).footprint (N.sourceGuard : ℤ))
    (hSourceBox : ∀ p ∈ J.disjSum K, ∀ i,
      (continuingLaneClip X Y p).footprint.SeparatedBy (boxes i) (N.sourceGuard : ℤ))
    (hPhysicalSub : physical ⊆ Finset.univ.biUnion (fun i => (boxes i).finsetCells))
    (hPatch : FiniteRegionTiling (deleteAxisPalette P movie)
      ((Finset.univ.biUnion fun i => (boxes i).finsetCells) \ physical))
    (r : CollectorPhaseGroup M) :
    Nonempty (ActiveCollectorPhaseSeed cutoff P M movie A physical J X K Y r
      (C.cell (collectorPhaseIndex M r).val).lower (C.cell (collectorPhaseIndex M r).val).width
      minimum (middleCollectorNativeCount physicalCount) (2 * sourceCount) oldBound (oldClear r.1)
      (cellSize r.1) (meshSize r.1)) := by
  let all := J.disjSum K
  let src := continuingLaneClip X Y
  let term := actualCollectorTerminal X Y
  let active := all.filter (fun p => (term p).phaseGroup = r)
  let idx := actualCollectorContinuingIndex J X K Y r
  let cell := C.cell (collectorPhaseIndex M r).val
  have hFoot (p : ι ⊕ κ) : (term p).footprint = (src p).footprint := by cases p <;> rfl
  have hNorm (p : ι ⊕ κ) : (term p).normal = (src p).normal := by cases p <;> rfl
  have hIdx (p : ι ⊕ κ) (hp : p ∈ idx) : p ∈ all :=
    continuingLaneIndex_subset J (actualCollectorReceive X) K (actualCollectorEmit Y) _ hp
  have hActive (p : ι ⊕ κ) (hp : p ∈ active) : p ∈ all := (Finset.mem_filter.mp hp).1
  have hk : (collectorPhaseIndex M r).val < C.count := hCount.symm ▸ (collectorPhaseIndex M r).isLt
  obtain ⟨window, hNormalRoom, hEntering⟩ := N.exists_actualWindow A r hAmbient
  obtain ⟨hTime, hLateral, hSpan, hTransverse, hOrder⟩ :=
    N.actual_geometry_thresholds A r cell.width hAmbient (hClock _ hk)
  have hTimes := actualCollector_active_terminal_times C J X K Y hLeft hRight r
  have hOldGap : oldClear r.1 ≤ N.sourceGuard := by
    have h := N.gap r.1
    have hs := N.source_short_wall
    omega
  have hClipSpine : 3 * (N.fine : ℕ) + N.earlyGap ≤ N.sourceGuard := by
    have h := N.source_short_wall
    omega
  have hTermMargins (p : ι ⊕ κ) (hp : p ∈ all) :
      (term p).NormalWallMargins (extrudedBox movie cell.lower cell.width A) (pad + (M : ℕ)) := by
    unfold PeriodicMovieClip.NormalWallMargins
    rw [(term p).normalLength_cast]
    simp only [PeriodicMovieClip.normalStart, PeriodicMovieClip.axis, add_sub_cancel,
      extrudedBox_transverse_lower, extrudedBox_transverse_upper, hFoot, hNorm]
    have hb := Int.ofNat_le.mpr (le_max_right cutoff (pad + (M : ℕ)))
    exact ⟨((hOwnWall p hp).1).imp_right (hb.trans ·), ((hOwnWall p hp).2).imp_right (hb.trans ·)⟩
  have hClip (p : ι ⊕ κ) (hp : p ∈ active) := hTimes p hp
  have hRegistry : ∀ p ∈ idx, ∀ q ∈ Finset.univ.disjSum active,
      (src p).footprint.SeparatedBy (Sum.elim boxes (fun p => (term p).footprint) q)
        ((N.registeredGap + N.loss : ℕ) : ℤ) := by
    apply actualCollector_raw_registry_guard J X K Y r boxes ((N.registeredGap + N.loss : ℕ) : ℤ)
    · intro p hp q hq hne
      exact (hPair hp hq hne).lower_gap (Int.ofNat_le.mpr N.source_registry)
    · intro p hp i
      exact (hSourceBox p (hIdx p hp) i).lower_gap (Int.ofNat_le.mpr N.source_registry)
  refine ⟨{
    physicalKey := υ
    finite := inferInstance
    boxes := boxes
    pad := pad
    window := window
    fine := N.fine
    registeredGap := N.registeredGap
    loss := N.loss
    bound := rawBound
    earlyGap := N.earlyGap
    spineMinimum := spineMinimum
    capMinimum := capMinimum
    physicalBound := physicalBound
    spineNativeCount := physicalCount
    spineForeignCount := 2 * sourceCount
    guard := N.guard
    width := N.width
    normalSize := N.normalSize
    hC := hCell r.1
    hFine := N.fine.pos
    hDiv := (N.fine_cell r.1).1
    hTime := hTime
    hLateral := hLateral
    hOrder := hOrder
    solve := N.solve r.1
    hSourceCount := hPhysicalCount
    hForeignCount := Nat.mul_le_mul_left 2 hSources
    hNativeCount := le_rfl
    hCarrierCount := Nat.mul_le_mul_left 2 hSources
    hPad := hPad
    hGap := N.gap r.1
    hRegisteredGuard := N.registered_guard
    hRegisteredClip := by exact_mod_cast N.registered_clip r.1
    hRegisteredZero := Int.natCast_nonneg _
    hNormal := hNormalRoom
    hTransverse := hTransverse
    hBoxNest := hBoxNest
    hBoxSize := hBoxSize
    hBoxWalls := fun i j => ⟨((hBoxWall i j).1).imp_right (N.source_physical.trans ·),
      ((hBoxWall i j).2).imp_right (N.source_physical.trans ·)⟩
    hBoxPair := fun _ _ hne => (hBoxPair hne).lower_gap N.source_physical
    hBoxClip := ?_
    hClip := ?_
    hClipWalls := fun p hp => hTermMargins p (hActive p hp)
    hClipSpineWalls := ?_
    hClipPair := ?_
    hPhysicalSub := hPhysicalSub
    hPatch := hPatch
    hLoss := by simpa only [middleCollectorLoss] using N.loss_eq
    hPeriod := C.cell_width_dvd hk
    hFineM := N.fine_period
    hFloor := (N.fine_cell r.1).2
    hSpan := hSpan
    hWindow := hEntering
    hRawNest := fun p hp => hNest p (hIdx p hp)
    hRawWidth := ?_
    hRawShort := fun p hp j hj => ((hShort p (hIdx p hp) j hj).2).trans (Int.ofNat_le.mpr (min_le_left _ _))
    hOwnWall := ?_
    hFarOwn := fun p hp _ => (hFar p (hIdx p hp)).imp
      ((Int.ofNat_le.mpr N.source_far).trans ·) ((Int.ofNat_le.mpr N.source_far).trans ·)
    hRawShortWalls := fun p hp j hj => ⟨(Int.ofNat_le.mpr N.source_short_wall).trans (hShortWall p (hIdx p hp) j hj).1,
      (Int.ofNat_le.mpr N.source_short_wall).trans (hShortWall p (hIdx p hp) j hj).2⟩
    hRawPair := fun p hp q hq hne => (hPair (hIdx p hp) (hIdx q hq) hne).lower_gap (Int.ofNat_le.mpr (N.source_pair r.1))
    hRawRegistry := hRegistry }⟩
  · intro i p hp
    rw [hFoot]
    exact (hSourceBox p (hActive p hp) i).symm.lower_gap N.source_physical
  · intro p hp
    have ha := hActive p hp
    have ht := hClip p hp
    have hw : minimum ≤ (term p).width ∧ (term p).width ≤ oldBound := by
      cases p with
      | inl p => exact hLeftWidth p (Finset.inl_mem_disjSum.mp ha)
      | inr p => exact hRightWidth p (Finset.inr_mem_disjSum.mp ha)
    refine ⟨by rw [hFoot]; exact hNest p ha, ⟨ht.1, ht.2.1⟩, ht.2.2, hw, ?_, ?_⟩
    · intro j hj
      rw [hNorm] at hj
      rw [hFoot]
      exact ⟨(Int.ofNat_le.mpr (le_max_right _ _)).trans (hShort p ha j hj).1,
        (hShort p ha j hj).2.trans (Int.ofNat_le.mpr (min_le_right _ _))⟩
    · intro j hj
      rw [hNorm] at hj
      rw [hFoot]
      have h := hShortWall p ha j hj
      have hg := Int.ofNat_le.mpr hOldGap
      dsimp only [src]
      exact ⟨by omega, by omega⟩
  · intro p hp j hj
    rw [hNorm] at hj
    rw [hFoot]
    have h := hShortWall p (hActive p hp) j hj
    have hg := Int.ofNat_le.mpr hClipSpine
    push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hg
    dsimp only [src]
    exact ⟨by omega, by omega⟩
  · intro p hp q hq hne _
    rw [hFoot, hFoot]
    apply (hPair (hActive p hp) (hActive q hq) hne).lower_gap
    exact_mod_cast N.source_same_face r.1
  · intro p hp j
    by_cases hj : j = (src p).normal
    · subst j
      exact (src p).normal_width_ge_early_cutoff hCutM (hNormalPositive p (hIdx p hp))
    · exact (Int.ofNat_le.mpr (le_max_left _ _)).trans (hShort p (hIdx p hp) j hj).1
  · intro p hp
    have hb := Int.ofNat_le.mpr (le_max_left cutoff (pad + (M : ℕ)))
    exact ⟨((hOwnWall p (hIdx p hp)).1).imp_right (hb.trans ·),
      ((hOwnWall p (hIdx p hp)).2).imp_right (hb.trans ·)⟩

end ContinuousRectangleTilings
