import Theorems.RectangleTilingsPositiveActiveCollectorPhase

/-! Assemble the whole literal two-ended collector from original geometric
phase seeds. Neither native enclosures nor per-phase positive fillers are
supplied. The actual grouped target solvers are selected uniformly here;
the native spines and raw-lane positive shells are constructed internally. -/

set_option autoImplicit false
set_option maxHeartbeats 24000000
noncomputable section
namespace ContinuousRectangleTilings
open scoped BigOperators Classical
open StraightMovieBridge

structure ActiveCollectorPhaseSeed {ι κ : Type} (cutoff : ℕ) (P : Finset (Box 4)) (M : ℕ+)
    (movie : Fin 4) (A : HalfOpenLatticeBox 3) (physical : Finset (Site 3))
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) (r : CollectorPhaseGroup M)
    (time : ℤ) (height minimum nativeCount carrierCount oldBound oldClear C mesh : ℕ) where
  physicalKey : Type
  finite : Fintype physicalKey
  boxes : physicalKey → HalfOpenLatticeBox 3
  pad : ℕ
  window : SelectedLiteralPhaseWindow A r pad
  fine : ℕ
  registeredGap : ℕ
  loss : ℕ
  bound : ℕ
  earlyGap : ℕ
  spineMinimum : ℕ
  capMinimum : ℕ
  physicalBound : ℕ
  spineNativeCount : ℕ
  spineForeignCount : ℕ
  guard : ℤ
  width : ℤ
  normalSize : ℤ
  hC : 0 < C
  hFine : 0 < fine
  hDiv : C ∣ fine
  hTime : ((2 * mesh + 6 * C + 1 : ℕ) : ℤ) ≤ height
  hLateral : ∀ j ≠ r.1, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ A.upper j - A.lower j
  hOrder : ∀ j, A.lower j ≤ A.upper j
  solve : ProjectedPhaseSpineAt (ContinuousRectangleTilings.phaseNativePalette P movie r.1) M fine spineMinimum capMinimum
    physicalBound (max (bound + loss + loss) oldBound) (pad + (M : ℕ)) spineNativeCount spineForeignCount
    earlyGap guard width normalSize
  hSourceCount : @Fintype.card physicalKey finite ≤ spineNativeCount
  hForeignCount : 2 * (J.card + K.card) ≤ spineForeignCount
  hNativeCount : 8 * (spineNativeCount + 8) + 1 + spineNativeCount + 32 ≤ nativeCount
  hCarrierCount : 2 * (J.card + K.card) ≤ carrierCount
  hPad : capMinimum ≤ pad
  hGap : 3 * mesh + 3 * C + 1 + oldClear ≤ earlyGap
  hRegisteredGuard : guard ≤ (registeredGap : ℤ)
  hRegisteredClip : 3 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ) ≤ registeredGap
  hRegisteredZero : (0 : ℤ) ≤ registeredGap
  hNormal : normalSize ≤ window.finish - window.start
  hTransverse : ∀ j ≠ r.1, width ≤ A.upper j - A.lower j
  hBoxNest : ∀ i, (boxes i).IsNestedIn A
  hBoxSize : ∀ i j, (spineMinimum : ℤ) ≤ (boxes i).upper j - (boxes i).lower j ∧
    (boxes i).upper j - (boxes i).lower j ≤ (physicalBound : ℤ)
  hBoxWalls : ∀ i j, ((boxes i).lower j = A.lower j ∨ guard ≤ (boxes i).lower j - A.lower j) ∧
    ((boxes i).upper j = A.upper j ∨ guard ≤ A.upper j - (boxes i).upper j)
  hBoxPair : Pairwise fun i k => (boxes i).SeparatedBy (boxes k) guard
  hBoxClip : ∀ i p, p ∈ ((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)) → (boxes i).SeparatedBy ((actualCollectorTerminal X Y) p).footprint guard
  hClip : ∀ p ∈ ((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)), ((actualCollectorTerminal X Y) p).footprint.IsNestedIn A ∧
    (time ≤ ((actualCollectorTerminal X Y) p).start ∧ ((actualCollectorTerminal X Y) p).start + (((actualCollectorTerminal X Y) p).width : ℤ) ≤ time + (height : ℤ)) ∧
    (if (actualCollectorUpper (ι := ι) (κ := κ)) p then ((actualCollectorTerminal X Y) p).start + (((actualCollectorTerminal X Y) p).width : ℤ) = time + (height : ℤ) else ((actualCollectorTerminal X Y) p).start = time) ∧
    (minimum ≤ ((actualCollectorTerminal X Y) p).width ∧ ((actualCollectorTerminal X Y) p).width ≤ oldBound) ∧
    (∀ j ≠ ((actualCollectorTerminal X Y) p).normal, (minimum : ℤ) ≤ ((actualCollectorTerminal X Y) p).footprint.upper j - ((actualCollectorTerminal X Y) p).footprint.lower j ∧
    ((actualCollectorTerminal X Y) p).footprint.upper j - ((actualCollectorTerminal X Y) p).footprint.lower j ≤ (oldBound : ℤ)) ∧
    (∀ j ≠ ((actualCollectorTerminal X Y) p).normal, A.lower j + (oldClear : ℤ) ≤ ((actualCollectorTerminal X Y) p).footprint.lower j ∧
    ((actualCollectorTerminal X Y) p).footprint.upper j + (oldClear : ℤ) ≤ A.upper j)
  hClipWalls : ∀ p ∈ ((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)), ((actualCollectorTerminal X Y) p).NormalWallMargins (extrudedBox movie time height A) (pad + (M : ℕ))
  hClipSpineWalls : ∀ p ∈ ((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)), ∀ j ≠ ((actualCollectorTerminal X Y) p).normal,
    A.lower j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ ((actualCollectorTerminal X Y) p).footprint.lower j ∧
    ((actualCollectorTerminal X Y) p).footprint.upper j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ A.upper j
  hClipPair : (((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)) : Set (ι ⊕ κ)).Pairwise fun p q => (actualCollectorUpper (ι := ι) (κ := κ)) p = (actualCollectorUpper (ι := ι) (κ := κ)) q →
    ((actualCollectorTerminal X Y) p).footprint.SeparatedBy ((actualCollectorTerminal X Y) q).footprint
    (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ) + (oldClear : ℤ))
  hPhysicalSub : physical ⊆ (@Finset.univ physicalKey finite).biUnion (fun i => (boxes i).finsetCells)
  hPatch : FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
    (((@Finset.univ physicalKey finite).biUnion fun i => (boxes i).finsetCells) \ physical)
  hLoss : loss = cutoff + 3 * fine + 2 * (pad + (M : ℕ)) + (cutoff + (M : ℕ)) + (M : ℕ) * (cutoff + 1)
  hPeriod : (M : ℕ) ∣ height
  hFineM : (M : ℕ) ∣ fine
  hFloor : 4 * C ≤ fine
  hSpan : ∀ j ≠ r.1, (fine : ℤ) ≤ A.upper j - A.lower j
  hWindow : 2 * (((M : ℕ) * (cutoff + 1) : ℕ) : ℤ) ≤ window.finish - window.start
  hRawNest : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), ((fun p => (continuingLaneClip X Y p).footprint) p).IsNestedIn A
  hRawWidth : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), ∀ j, (cutoff : ℤ) ≤ ((fun p => (continuingLaneClip X Y p).footprint) p).upper j - ((fun p => (continuingLaneClip X Y p).footprint) p).lower j
  hRawShort : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), ∀ j ≠ (fun p => (continuingLaneClip X Y p).normal) p, ((fun p => (continuingLaneClip X Y p).footprint) p).upper j - ((fun p => (continuingLaneClip X Y p).footprint) p).lower j ≤ (bound : ℤ)
  hOwnWall : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r),
    (((fun p => (continuingLaneClip X Y p).footprint) p).lower ((fun p => (continuingLaneClip X Y p).normal) p) = A.lower ((fun p => (continuingLaneClip X Y p).normal) p) ∨ (cutoff : ℤ) ≤ ((fun p => (continuingLaneClip X Y p).footprint) p).lower ((fun p => (continuingLaneClip X Y p).normal) p) - A.lower ((fun p => (continuingLaneClip X Y p).normal) p)) ∧
    (((fun p => (continuingLaneClip X Y p).footprint) p).upper ((fun p => (continuingLaneClip X Y p).normal) p) = A.upper ((fun p => (continuingLaneClip X Y p).normal) p) ∨ (cutoff : ℤ) ≤ A.upper ((fun p => (continuingLaneClip X Y p).normal) p) - ((fun p => (continuingLaneClip X Y p).footprint) p).upper ((fun p => (continuingLaneClip X Y p).normal) p))
  hFarOwn : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), (fun p => (continuingLaneClip X Y p).normal) p ≠ r.1 →
    ((cutoff + 3 * fine : ℕ) : ℤ) ≤ ((fun p => (continuingLaneClip X Y p).footprint) p).lower ((fun p => (continuingLaneClip X Y p).normal) p) - A.lower ((fun p => (continuingLaneClip X Y p).normal) p) ∨
    ((cutoff + 3 * fine : ℕ) : ℤ) ≤ A.upper ((fun p => (continuingLaneClip X Y p).normal) p) - ((fun p => (continuingLaneClip X Y p).footprint) p).upper ((fun p => (continuingLaneClip X Y p).normal) p)
  hRawShortWalls : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), ∀ j ≠ (fun p => (continuingLaneClip X Y p).normal) p,
    ((3 * fine + earlyGap + loss : ℕ) : ℤ) ≤ ((fun p => (continuingLaneClip X Y p).footprint) p).lower j - A.lower j ∧
    ((3 * fine + earlyGap + loss : ℕ) : ℤ) ≤ A.upper j - ((fun p => (continuingLaneClip X Y p).footprint) p).upper j
  hRawPair : ((actualCollectorContinuingIndex J X K Y r) : Set (ι ⊕ κ)).Pairwise fun p q => ((fun p => (continuingLaneClip X Y p).footprint) p).SeparatedBy ((fun p => (continuingLaneClip X Y p).footprint) q) ((6 * C + 1 + loss + loss : ℕ) : ℤ)
  hRawRegistry : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), ∀ q ∈ (@Finset.univ physicalKey finite).disjSum ((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)),
    ((fun p => (continuingLaneClip X Y p).footprint) p).SeparatedBy (Sum.elim boxes (fun b => ((actualCollectorTerminal X Y) b).footprint) q) ((registeredGap + loss : ℕ) : ℤ)

theorem TwoAxisCondition.exists_uniform_activeConstructedTwoEndedCollector_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D cutoff : ℕ, 0 < D ∧ 0 < cutoff ∧ cutoff ≤ D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∀ oldBound : ℕ, ∃ K oldFat oldClear : Fin 3 → ℕ,
    (∀ axis, 0 < oldFat axis ∧ 0 < oldClear axis) ∧
    ∀ nativeCount carrierCount : ℕ,
    ∃ fat clear : Fin 3 → ℕ, (∀ axis, 0 < fat axis ∧ 0 < clear axis) ∧
    ∃ budget : ∀ axis : Fin 3, GroupedPhaseBudget M a (K axis) (oldFat axis) (oldClear axis)
      (fat axis) (clear axis) oldBound (oldBound + 2 * (Finset.univ.sup oldClear)),
    ∀ {ι κ : Type} {start finish : ℤ}
      (C : LiteralMovieChronology start finish M) (_hCount : C.count = 3 * (M : ℕ))
      (A : HalfOpenLatticeBox 3) (physical : Finset (Site 3))
      (J : Finset ι) (X : ι → StraightMovieBridge M movie)
      (H : Finset κ) (Y : κ → StraightMovieBridge M movie)
      (sourceL : ι → Finset (Site 4)) (sourceR : κ → Finset (Site 4)),
    let _all := J.disjSum H
    let _terminal := Sum.elim (fun p => (X p).incoming) (fun q => (Y q).outgoing)
    let receive := fun p => (collectorPhaseIndex M (X p).incoming.phaseGroup).val
    let emit := fun q => (collectorPhaseIndex M (Y q).outgoing.phaseGroup).val
    let _upper : ι ⊕ κ → Bool := Sum.elim (fun _ => false) (fun _ => true)
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ physical) = 0 →
    (∀ p ∈ J, (X p).outgoing.footprint.finsetCells ⊆ A.finsetCells \ physical) →
    (∀ q ∈ H, (Y q).outgoing.footprint.finsetCells ⊆ A.finsetCells \ physical) →
    (J : Set ι).PairwiseDisjoint (fun p => (X p).outgoing.footprint.finsetCells) →
    (H : Set κ).PairwiseDisjoint (fun p => (Y p).outgoing.footprint.finsetCells) →
    (∀ p ∈ J, ∀ q ∈ H, Disjoint (X p).outgoing.footprint.finsetCells (Y q).outgoing.footprint.finsetCells) →
    (∀ p ∈ J, (X p).cut ≤ start ∧ (X p).arrival = (C.cell (receive p)).lower ∧
      (X p).arrivalWidth ≤ (C.cell (receive p)).width) →
    (∀ q ∈ H, (Y q).cut = (C.cell (emit q)).upper ∧ finish ≤ (Y q).arrival ∧
      (Y q).outgoing.width ≤ (C.cell (emit q)).width) →
    (∑ p ∈ J, finiteRegionCharge P (sourceL p)) + (∑ p ∈ H, finiteRegionCharge P (sourceR p)) = 0 →
    (∀ p ∈ J, finiteRegionCharge P (sourceL p) + finiteRegionCharge P (X p).incoming.movieCells = 0) →
    (∀ p ∈ H, finiteRegionCharge P (sourceR p) + finiteRegionCharge P (Y p).outgoing.movieCells = 0) →
    ∀ (_seed : ∀ r : CollectorPhaseGroup M,
      ActiveCollectorPhaseSeed cutoff P M movie A physical J X H Y r
        (C.cell (collectorPhaseIndex M r).val).lower (C.cell (collectorPhaseIndex M r).val).width
        minimum nativeCount carrierCount oldBound (oldClear r.1) (budget r.1).C (budget r.1).mesh),
    let bridges := (J.biUnion fun p => (X p).cells) ∪ (H.biUnion fun q => (Y q).cells)
    let reserve := bridges.filter (fun u => start ≤ u movie ∧ u movie < finish)
    reserve ⊆ extrudedRegion movie start C.height (A.finsetCells \ physical) ∧
      FiniteRegionTiling P (extrudedRegion movie start C.height (A.finsetCells \ physical) \ reserve) := by
  obtain ⟨cutoff, hCutoff, construct⟩ := hP.exists_uniform_positiveActiveActualMiddleCollectorPhase_four
  obtain ⟨d, hd, select⟩ := hP.exists_groupedTargetBlockFamily_four movie
  let D := max d cutoff
  refine ⟨D, cutoff, hd.trans_le (le_max_left _ _), hCutoff, le_max_right _ _, ?_⟩
  intro M hM hDM
  have hDTarget : d ≤ (M : ℕ) := (le_max_left _ _).trans hDM
  have hCutM : cutoff ≤ (M : ℕ) := (le_max_right _ _).trans hDM
  obtain ⟨minimum, hMinimum, select⟩ := select M hM hDTarget
  refine ⟨minimum, hMinimum, ?_⟩
  intro a ha haM oldBound
  obtain ⟨K, oldFat, oldClear, hEarly, select⟩ := select a ha haM 1 oldBound
  refine ⟨K, oldFat, oldClear, hEarly, ?_⟩
  intro nativeCount carrierCount
  obtain ⟨fat, clear, hLate, budget, solve⟩ := select nativeCount carrierCount
    (oldBound + 2 * (Finset.univ.sup oldClear))
  refine ⟨fat, clear, hLate, budget, ?_⟩
  intro ι κ start finish C hCount A physical J X H Y sourceL sourceR all terminal receive emit upper
    hAmbient hJ hH hSepJ hSepH hCross hTimeL hTimeR hSource hL hR seed bridges reserve
  have hTerminal := StraightMovieBridge.twoEndedTerminal_pairwise J X H Y hSepJ hSepH hCross
  have hZero := StraightMovieBridge.twoEndedTerminal_charge_zero_of_source_sum
    J X H Y sourceL sourceR hTerminal hSource hL hR
  have hFrame (axis : Fin 3) : oldBound + 2 * oldClear axis ≤ oldBound + 2 * (Finset.univ.sup oldClear) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Finset.le_sup (Finset.mem_univ axis))) oldBound
  apply StraightMovieBridge.tile_twoEndedCollector_of_phaseSlots hP hM C hCount A.finsetCells physical
    J X H Y hTerminal hZero hAmbient hJ hH hSepJ hSepH hCross hTimeL hTimeR
  intro r _ _ _ _ _
  let S := seed r
  letI : Fintype S.physicalKey := S.finite
  exact construct M hM movie A J X H Y S.boxes physical r S.pad S.window
    (C.cell (collectorPhaseIndex M r).val).lower (C.cell (collectorPhaseIndex M r).val).width
    (budget r.1).C (budget r.1).mesh S.fine S.registeredGap S.loss S.bound S.earlyGap
    minimum S.spineMinimum S.capMinimum S.physicalBound S.spineNativeCount S.spineForeignCount nativeCount
    carrierCount oldBound (oldClear r.1) S.guard S.width S.normalSize
    S.hC S.hFine S.hDiv S.hTime S.hLateral S.hOrder S.solve S.hSourceCount S.hForeignCount S.hNativeCount
    S.hCarrierCount S.hPad S.hGap S.hRegisteredGuard S.hRegisteredClip S.hRegisteredZero S.hNormal S.hTransverse
    S.hBoxNest S.hBoxSize S.hBoxWalls S.hBoxPair S.hBoxClip S.hClip S.hClipWalls S.hClipSpineWalls S.hClipPair
    S.hPhysicalSub S.hPatch hAmbient S.hLoss hCutM S.hPeriod S.hFineM S.hFloor S.hSpan S.hWindow S.hRawNest
    S.hRawWidth S.hRawShort S.hOwnWall S.hFarOwn S.hRawShortWalls S.hRawPair S.hRawRegistry
    (oldBound + 2 * (Finset.univ.sup oldClear)) (hFrame r.1) (solve r.1) hTerminal hZero

end ContinuousRectangleTilings
