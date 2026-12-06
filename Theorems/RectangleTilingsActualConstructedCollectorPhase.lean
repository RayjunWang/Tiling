import Theorems.RectangleTilingsConstructedMiddlePhase
import Theorems.RectangleTilingsActualContinuingLaneCatalogue

/-! Instantiate the constructed middle phase on the actual tagged two-ended
collector lanes, with the original endpoint clips and literal old-lane union. -/

set_option autoImplicit false
set_option maxHeartbeats 24000000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical
open StraightMovieBridge

def actualCollectorReceive {ι : Type} {M : ℕ+} {movie : Fin 4}
    (X : ι → StraightMovieBridge M movie) (p : ι) : ℕ :=
  (collectorPhaseIndex M (X p).incoming.phaseGroup).val

def actualCollectorEmit {κ : Type} {M : ℕ+} {movie : Fin 4}
    (Y : κ → StraightMovieBridge M movie) (p : κ) : ℕ :=
  (collectorPhaseIndex M (Y p).outgoing.phaseGroup).val

def actualCollectorContinuingIndex {ι κ : Type} {M : ℕ+} {movie : Fin 4}
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) (r : CollectorPhaseGroup M) : Finset (ι ⊕ κ) :=
  continuingLaneIndex J (actualCollectorReceive X) K (actualCollectorEmit Y) (collectorPhaseIndex M r).val

def actualCollectorTerminal {ι κ : Type} {M : ℕ+} {movie : Fin 4}
    (X : ι → StraightMovieBridge M movie) (Y : κ → StraightMovieBridge M movie) :
    ι ⊕ κ → PeriodicMovieClip M movie :=
  Sum.elim (fun p => (X p).incoming) (fun q => (Y q).outgoing)

def actualCollectorUpper {ι κ : Type} : ι ⊕ κ → Bool := Sum.elim (fun _ => false) (fun _ => true)

theorem TwoAxisCondition.exists_uniform_actualMiddleCollectorPhase_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) :
    ∃ cutoff : ℕ, 0 < cutoff ∧ ∀ (M : ℕ+)
    (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {ι κ υ : Type} [Fintype υ] (movie : Fin 4) (A : HalfOpenLatticeBox 3)
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie)
    (boxes : υ → HalfOpenLatticeBox 3) (physical : Finset (Site 3))
    (r : CollectorPhaseGroup M) (pad : ℕ) (window : SelectedLiteralPhaseWindow A r pad)
    (time : ℤ) (height C mesh fine registeredGap loss bound earlyGap : ℕ)
    (minimum spineMinimum capMinimum physicalBound spineNativeCount spineForeignCount
      nativeCount carrierCount oldBound oldClear : ℕ) (guard width normalSize : ℤ)
    (_hC : 0 < C) (_hFine : 0 < fine) (_hDiv : C ∣ fine)
    (_hTime : ((2 * mesh + 6 * C + 1 : ℕ) : ℤ) ≤ height)
    (_hLateral : ∀ j ≠ r.1, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ A.upper j - A.lower j)
    (_hOrder : ∀ j, A.lower j ≤ A.upper j)
    (_solve : ProjectedPhaseSpineAt (ContinuousRectangleTilings.phaseNativePalette P movie r.1) M fine spineMinimum capMinimum
      physicalBound (max (bound + loss + loss) oldBound) (pad + (M : ℕ)) spineNativeCount spineForeignCount
      earlyGap guard width normalSize)
    (_hSourceCount : Fintype.card υ ≤ spineNativeCount)
    (_hForeignCount : 2 * (J.card + K.card) ≤ spineForeignCount)
    (_hNativeCount : 8 * (spineNativeCount + 8) + 1 + spineNativeCount + 32 ≤ nativeCount)
    (_hCarrierCount : 2 * (J.card + K.card) ≤ carrierCount) (_hPad : capMinimum ≤ pad)
    (_hGap : 3 * mesh + 3 * C + 1 + oldClear ≤ earlyGap)
    (_hRegisteredGuard : guard ≤ (registeredGap : ℤ))
    (_hRegisteredClip : 3 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ) ≤ registeredGap)
    (_hRegisteredZero : (0 : ℤ) ≤ registeredGap)
    (_hNormal : normalSize ≤ window.finish - window.start)
    (_hTransverse : ∀ j ≠ r.1, width ≤ A.upper j - A.lower j)
    (_hBoxNest : ∀ i, (boxes i).IsNestedIn A)
    (_hBoxSize : ∀ i j, (spineMinimum : ℤ) ≤ (boxes i).upper j - (boxes i).lower j ∧
      (boxes i).upper j - (boxes i).lower j ≤ (physicalBound : ℤ))
    (_hBoxWalls : ∀ i j, ((boxes i).lower j = A.lower j ∨ guard ≤ (boxes i).lower j - A.lower j) ∧
      ((boxes i).upper j = A.upper j ∨ guard ≤ A.upper j - (boxes i).upper j))
    (_hBoxPair : Pairwise fun i k => (boxes i).SeparatedBy (boxes k) guard)
    (_hBoxClip : ∀ i p, p ∈ (J.disjSum K) → (boxes i).SeparatedBy ((actualCollectorTerminal X Y) p).footprint guard)
    (_hClip : ∀ p ∈ (J.disjSum K), ((actualCollectorTerminal X Y) p).footprint.IsNestedIn A ∧
      (time ≤ ((actualCollectorTerminal X Y) p).start ∧ ((actualCollectorTerminal X Y) p).start + (((actualCollectorTerminal X Y) p).width : ℤ) ≤ time + (height : ℤ)) ∧
      (if (actualCollectorUpper (ι := ι) (κ := κ)) p then ((actualCollectorTerminal X Y) p).start + (((actualCollectorTerminal X Y) p).width : ℤ) = time + (height : ℤ) else ((actualCollectorTerminal X Y) p).start = time) ∧
      (minimum ≤ ((actualCollectorTerminal X Y) p).width ∧ ((actualCollectorTerminal X Y) p).width ≤ oldBound) ∧
      (∀ j ≠ ((actualCollectorTerminal X Y) p).normal, (minimum : ℤ) ≤ ((actualCollectorTerminal X Y) p).footprint.upper j - ((actualCollectorTerminal X Y) p).footprint.lower j ∧
        ((actualCollectorTerminal X Y) p).footprint.upper j - ((actualCollectorTerminal X Y) p).footprint.lower j ≤ (oldBound : ℤ)) ∧
      (∀ j ≠ ((actualCollectorTerminal X Y) p).normal, A.lower j + (oldClear : ℤ) ≤ ((actualCollectorTerminal X Y) p).footprint.lower j ∧
        ((actualCollectorTerminal X Y) p).footprint.upper j + (oldClear : ℤ) ≤ A.upper j))
    (_hClipWalls : ∀ p ∈ (J.disjSum K), ((actualCollectorTerminal X Y) p).NormalWallMargins (extrudedBox movie time height A) (pad + (M : ℕ)))
    (_hClipSpineWalls : ∀ p ∈ (J.disjSum K), ∀ j ≠ ((actualCollectorTerminal X Y) p).normal,
      A.lower j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ ((actualCollectorTerminal X Y) p).footprint.lower j ∧
        ((actualCollectorTerminal X Y) p).footprint.upper j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ A.upper j)
    (_hClipPair : ((J.disjSum K) : Set (ι ⊕ κ)).Pairwise fun p q => (actualCollectorUpper (ι := ι) (κ := κ)) p = (actualCollectorUpper (ι := ι) (κ := κ)) q →
      ((actualCollectorTerminal X Y) p).footprint.SeparatedBy ((actualCollectorTerminal X Y) q).footprint
        (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ) + (oldClear : ℤ)))
    (_hPhysicalSub : physical ⊆ Finset.univ.biUnion (fun i => (boxes i).finsetCells))
    (_hPatch : FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      ((Finset.univ.biUnion fun i => (boxes i).finsetCells) \ physical))
    (_hCharge : finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ physical) = 0)
    (_hLoss : loss = cutoff + 3 * fine + 2 * (pad + (M : ℕ)) + (cutoff + (M : ℕ)) + (M : ℕ) * (cutoff + 1))
    (_hCutMod : cutoff ≤ (M : ℕ)) (_hPeriod : (M : ℕ) ∣ height) (_hFineM : (M : ℕ) ∣ fine)
    (_hFloor : 4 * C ≤ fine) (_hSpan : ∀ j ≠ r.1, (fine : ℤ) ≤ A.upper j - A.lower j)
    (_hWindow : 2 * (((M : ℕ) * (cutoff + 1) : ℕ) : ℤ) ≤ window.finish - window.start)
    (_hRawNest : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), ((fun p => (continuingLaneClip X Y p).footprint) p).IsNestedIn A)
    (_hRawWidth : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), ∀ j, (cutoff : ℤ) ≤ ((fun p => (continuingLaneClip X Y p).footprint) p).upper j - ((fun p => (continuingLaneClip X Y p).footprint) p).lower j)
    (_hRawShort : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), ∀ j ≠ (fun p => (continuingLaneClip X Y p).normal) p, ((fun p => (continuingLaneClip X Y p).footprint) p).upper j - ((fun p => (continuingLaneClip X Y p).footprint) p).lower j ≤ (bound : ℤ))
    (_hOwnWall : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r),
      (((fun p => (continuingLaneClip X Y p).footprint) p).lower ((fun p => (continuingLaneClip X Y p).normal) p) = A.lower ((fun p => (continuingLaneClip X Y p).normal) p) ∨ (cutoff : ℤ) ≤ ((fun p => (continuingLaneClip X Y p).footprint) p).lower ((fun p => (continuingLaneClip X Y p).normal) p) - A.lower ((fun p => (continuingLaneClip X Y p).normal) p)) ∧
      (((fun p => (continuingLaneClip X Y p).footprint) p).upper ((fun p => (continuingLaneClip X Y p).normal) p) = A.upper ((fun p => (continuingLaneClip X Y p).normal) p) ∨ (cutoff : ℤ) ≤ A.upper ((fun p => (continuingLaneClip X Y p).normal) p) - ((fun p => (continuingLaneClip X Y p).footprint) p).upper ((fun p => (continuingLaneClip X Y p).normal) p)))
    (_hFarOwn : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), (fun p => (continuingLaneClip X Y p).normal) p ≠ r.1 →
      ((cutoff + 3 * fine : ℕ) : ℤ) ≤ ((fun p => (continuingLaneClip X Y p).footprint) p).lower ((fun p => (continuingLaneClip X Y p).normal) p) - A.lower ((fun p => (continuingLaneClip X Y p).normal) p) ∨
      ((cutoff + 3 * fine : ℕ) : ℤ) ≤ A.upper ((fun p => (continuingLaneClip X Y p).normal) p) - ((fun p => (continuingLaneClip X Y p).footprint) p).upper ((fun p => (continuingLaneClip X Y p).normal) p))
    (_hRawShortWalls : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), ∀ j ≠ (fun p => (continuingLaneClip X Y p).normal) p,
      ((3 * fine + earlyGap + loss : ℕ) : ℤ) ≤ ((fun p => (continuingLaneClip X Y p).footprint) p).lower j - A.lower j ∧
      ((3 * fine + earlyGap + loss : ℕ) : ℤ) ≤ A.upper j - ((fun p => (continuingLaneClip X Y p).footprint) p).upper j)
    (_hRawPair : ((actualCollectorContinuingIndex J X K Y r) : Set (ι ⊕ κ)).Pairwise fun p q => ((fun p => (continuingLaneClip X Y p).footprint) p).SeparatedBy ((fun p => (continuingLaneClip X Y p).footprint) q) ((6 * C + 1 + loss + loss : ℕ) : ℤ))
    (_hRawRegistry : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), ∀ q ∈ Finset.univ.disjSum (J.disjSum K),
      ((fun p => (continuingLaneClip X Y p).footprint) p).SeparatedBy (Sum.elim boxes (fun b => ((actualCollectorTerminal X Y) b).footprint) q) ((registeredGap + loss : ℕ) : ℤ)),
    ∃ F : SingletonParkedCollectorPhase P M movie A physical (StraightMovieBridge.continuingCollectorLanes J X (actualCollectorReceive X) K Y (actualCollectorEmit Y) (collectorPhaseIndex M r).val)
      (J.disjSum K) (actualCollectorTerminal X Y) (actualCollectorUpper (ι := ι) (κ := κ)) time height r minimum nativeCount carrierCount oldBound oldClear C mesh,
      FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) F.nativeComplement := by
  obtain ⟨cutoff, hCutoff, construct⟩ := hP.exists_uniform_constructedMiddlePhase_four
  refine ⟨cutoff, hCutoff, ?_⟩
  intro M hM ι κ υ inst movie A J X K Y boxes physical r pad window time
    height C mesh fine registeredGap loss bound earlyGap minimum spineMinimum capMinimum physicalBound
    spineNativeCount spineForeignCount nativeCount carrierCount oldBound oldClear guard width normalSize
    hC hFine hDiv hTime hLateral hOrder solve hSourceCount hForeignCount hNativeCount hCarrierCount hPad hGap
    hRegisteredGuard hRegisteredClip hRegisteredZero hNormal hTransverse hBoxNest hBoxSize hBoxWalls hBoxPair
    hBoxClip hClip hClipWalls hClipSpineWalls hClipPair hPhysicalSub hPatch hCharge hLoss hCutMod hPeriod hFineM
    hFloor hSpan hWindow hRawNest hRawWidth hRawShort hOwnWall hFarOwn hRawShortWalls hRawPair hRawRegistry
  let idx := actualCollectorContinuingIndex J X K Y r
  let raw := fun p => (continuingLaneClip X Y p).footprint
  let own := fun p => (continuingLaneClip X Y p).normal
  have hAxes : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide
  let helper (p : ι ⊕ κ) := (hAxes (own p) r.1).choose
  have hHelpers (p : ι ⊕ κ) (_hp : p ∈ idx) : helper p ≠ own p ∧ helper p ≠ r.1 :=
    (hAxes (own p) r.1).choose_spec
  have hPer (p : ι ⊕ κ) (_hp : p ∈ idx) : (M : ℤ) ∣ (raw p).upper (own p) - (raw p).lower (own p) :=
    continuingLaneCatalogue_normal_period X Y p
  have hCount : idx.card + (J.disjSum K).card ≤ 2 * (J.card + K.card) := by
    have h := continuingLaneIndex_card_le J (actualCollectorReceive X) K (actualCollectorEmit Y) (collectorPhaseIndex M r).val
    rw [Finset.card_disjSum]
    change idx.card ≤ J.card + K.card at h
    omega
  have result := construct M hM movie A idx raw own helper boxes physical (J.disjSum K)
    (actualCollectorTerminal X Y) (actualCollectorUpper (ι := ι) (κ := κ)) r pad window time
    height C mesh fine registeredGap loss bound earlyGap minimum spineMinimum capMinimum physicalBound
    spineNativeCount spineForeignCount nativeCount carrierCount oldBound oldClear guard width normalSize
    hC hFine hDiv hTime hLateral hOrder solve hSourceCount (hCount.trans hForeignCount) hNativeCount
    (hCount.trans hCarrierCount) hPad hGap hRegisteredGuard hRegisteredClip hRegisteredZero hNormal hTransverse
    hBoxNest hBoxSize hBoxWalls hBoxPair hBoxClip hClip hClipWalls hClipSpineWalls hClipPair
    hPhysicalSub hPatch hCharge hLoss hCutMod hPeriod hFineM hFloor hSpan hWindow hRawNest hRawWidth
    hPer hRawShort hHelpers hOwnWall hFarOwn hRawShortWalls hRawPair hRawRegistry
  rw [← continuingLaneCatalogue_raw_readback J X (actualCollectorReceive X) K Y (actualCollectorEmit Y)
    (collectorPhaseIndex M r).val]
  exact result

end ContinuousRectangleTilings
