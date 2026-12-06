import Theorems.RectangleTilingsActiveMiddlePhaseApplication

/-! Select both the genuine continuing enlargement and the counted positive
native spine from original physical/terminal geometry. No selected enclosure,
target-block certificate, or native positive complement is supplied. -/

set_option autoImplicit false
set_option maxHeartbeats 24000000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical

theorem TwoAxisCondition.exists_uniform_activeConstructedMiddlePhase_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) :
    ∃ cutoff : ℕ, 0 < cutoff ∧ ∀ (M : ℕ+)
    (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {ε υ τ : Type} [Fintype υ] (movie : Fin 4) (A : HalfOpenLatticeBox 3)
    (I : Finset ε) (raw : ε → HalfOpenLatticeBox 3) (own helper : ε → Fin 3)
    (boxes : υ → HalfOpenLatticeBox 3) (physical : Finset (Site 3))
    (S : Finset τ) (clip : τ → PeriodicMovieClip M movie) (upper : τ → Bool)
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
    (_hForeignCount : I.card + S.card ≤ spineForeignCount)
    (_hNativeCount : 8 * (spineNativeCount + 8) + 1 + spineNativeCount + 32 ≤ nativeCount)
    (_hCarrierCount : I.card + S.card ≤ carrierCount) (_hPad : capMinimum ≤ pad)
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
    (_hBoxClip : ∀ i p, p ∈ (S.filter (fun p => (clip p).phaseGroup = r)) → (boxes i).SeparatedBy (clip p).footprint guard)
    (_hClip : ∀ p ∈ (S.filter (fun p => (clip p).phaseGroup = r)), (clip p).footprint.IsNestedIn A ∧
      (time ≤ (clip p).start ∧ (clip p).start + ((clip p).width : ℤ) ≤ time + (height : ℤ)) ∧
      (if upper p then (clip p).start + ((clip p).width : ℤ) = time + (height : ℤ) else (clip p).start = time) ∧
      (minimum ≤ (clip p).width ∧ (clip p).width ≤ oldBound) ∧
      (∀ j ≠ (clip p).normal, (minimum : ℤ) ≤ (clip p).footprint.upper j - (clip p).footprint.lower j ∧
        (clip p).footprint.upper j - (clip p).footprint.lower j ≤ (oldBound : ℤ)) ∧
      (∀ j ≠ (clip p).normal, A.lower j + (oldClear : ℤ) ≤ (clip p).footprint.lower j ∧
        (clip p).footprint.upper j + (oldClear : ℤ) ≤ A.upper j))
    (_hClipWalls : ∀ p ∈ (S.filter (fun p => (clip p).phaseGroup = r)), (clip p).NormalWallMargins (extrudedBox movie time height A) (pad + (M : ℕ)))
    (_hClipSpineWalls : ∀ p ∈ (S.filter (fun p => (clip p).phaseGroup = r)), ∀ j ≠ (clip p).normal,
      A.lower j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ (clip p).footprint.lower j ∧
        (clip p).footprint.upper j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ A.upper j)
    (_hClipPair : ((S.filter (fun p => (clip p).phaseGroup = r)) : Set τ).Pairwise fun p q => upper p = upper q →
      (clip p).footprint.SeparatedBy (clip q).footprint
        (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ) + (oldClear : ℤ)))
    (_hPhysicalSub : physical ⊆ Finset.univ.biUnion (fun i => (boxes i).finsetCells))
    (_hPatch : FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      ((Finset.univ.biUnion fun i => (boxes i).finsetCells) \ physical))
    (_hCharge : finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ physical) = 0)
    (_hLoss : loss = cutoff + 3 * fine + 2 * (pad + (M : ℕ)) + (cutoff + (M : ℕ)) + (M : ℕ) * (cutoff + 1))
    (_hCutMod : cutoff ≤ (M : ℕ)) (_hPeriod : (M : ℕ) ∣ height) (_hFineM : (M : ℕ) ∣ fine)
    (_hFloor : 4 * C ≤ fine) (_hSpan : ∀ j ≠ r.1, (fine : ℤ) ≤ A.upper j - A.lower j)
    (_hWindow : 2 * (((M : ℕ) * (cutoff + 1) : ℕ) : ℤ) ≤ window.finish - window.start)
    (_hRawNest : ∀ p ∈ I, (raw p).IsNestedIn A)
    (_hRawWidth : ∀ p ∈ I, ∀ j, (cutoff : ℤ) ≤ (raw p).upper j - (raw p).lower j)
    (_hOwnPeriod : ∀ p ∈ I, (M : ℤ) ∣ (raw p).upper (own p) - (raw p).lower (own p))
    (_hRawShort : ∀ p ∈ I, ∀ j ≠ own p, (raw p).upper j - (raw p).lower j ≤ (bound : ℤ))
    (_hSourceHelpers : ∀ p ∈ I, helper p ≠ own p ∧ helper p ≠ r.1)
    (_hOwnWall : ∀ p ∈ I,
      ((raw p).lower (own p) = A.lower (own p) ∨ (cutoff : ℤ) ≤ (raw p).lower (own p) - A.lower (own p)) ∧
      ((raw p).upper (own p) = A.upper (own p) ∨ (cutoff : ℤ) ≤ A.upper (own p) - (raw p).upper (own p)))
    (_hFarOwn : ∀ p ∈ I, own p ≠ r.1 →
      ((cutoff + 3 * fine : ℕ) : ℤ) ≤ (raw p).lower (own p) - A.lower (own p) ∨
      ((cutoff + 3 * fine : ℕ) : ℤ) ≤ A.upper (own p) - (raw p).upper (own p))
    (_hRawShortWalls : ∀ p ∈ I, ∀ j ≠ own p,
      ((3 * fine + earlyGap + loss : ℕ) : ℤ) ≤ (raw p).lower j - A.lower j ∧
      ((3 * fine + earlyGap + loss : ℕ) : ℤ) ≤ A.upper j - (raw p).upper j)
    (_hRawPair : (I : Set ε).Pairwise fun p q => (raw p).SeparatedBy (raw q) ((6 * C + 1 + loss + loss : ℕ) : ℤ))
    (_hRawRegistry : ∀ p ∈ I, ∀ q ∈ Finset.univ.disjSum (S.filter (fun p => (clip p).phaseGroup = r)),
      (raw p).SeparatedBy (Sum.elim boxes (fun b => (clip b).footprint) q) ((registeredGap + loss : ℕ) : ℤ)),
    ∃ F : SingletonParkedCollectorPhase P M movie A physical (I.biUnion fun p => (raw p).finsetCells)
      S clip upper time height r minimum nativeCount carrierCount oldBound oldClear C mesh,
      FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) F.nativeComplement := by
  obtain ⟨cutoff, hCutoff, build⟩ := hP.exists_uniform_controlledMiddleContinuingCatalogue_four
  refine ⟨cutoff, hCutoff, ?_⟩
  intro M hM ε υ τ inst movie A I raw own helper boxes physical S clip upper r pad window time
    height C mesh fine registeredGap loss bound earlyGap minimum spineMinimum capMinimum physicalBound
    spineNativeCount spineForeignCount nativeCount carrierCount oldBound oldClear guard width normalSize
    hC hFine hDiv hTime hLateral hOrder solve hSourceCount hForeignCount hNativeCount hCarrierCount hPad hGap
    hRegisteredGuard hRegisteredClip hRegisteredZero hNormal hTransverse hBoxNest hBoxSize hBoxWalls hBoxPair
    hBoxClip hClip hClipWalls hClipSpineWalls hClipPair hPhysicalSub hPatch hCharge hLoss hCutMod hPeriod hFineM
    hFloor hSpan hWindow hRawNest hRawWidth hOwnPeriod hRawShort hSourceHelpers hOwnWall hFarOwn hRawShortWalls
    hRawPair hRawRegistry
  subst loss
  let loss := cutoff + 3 * fine + 2 * (pad + (M : ℕ)) + (cutoff + (M : ℕ)) + (M : ℕ) * (cutoff + 1)
  have hHeight : 0 < height := by have hc := Int.natCast_pos.mpr hC; omega
  have hCutHeight : cutoff ≤ height := hCutMod.trans (Nat.le_of_dvd hHeight hPeriod)
  obtain ⟨D⟩ := build M hM C fine hFine hFineM hFloor A I raw own helper (Finset.univ.disjSum (S.filter (fun p => (clip p).phaseGroup = r)))
    (Sum.elim boxes (fun p => (clip p).footprint)) movie r pad window time height bound registeredGap earlyGap
    hCutHeight hPeriod hSpan hWindow hRawNest hRawWidth hOwnPeriod hRawShort hSourceHelpers hOwnWall hFarOwn
    hRawShortWalls hRawPair hRawRegistry
  let picked (p : ε) : Fin 3 := if hp : p ∈ I then ((D.data.phased p hp).2.2.2).choose else 0
  have hPicked (p : ε) (hp : p ∈ I) : picked p ≠ r.1 ∧
      (M : ℤ) ∣ (D.data.E p).upper (picked p) - (D.data.E p).lower (picked p) := by
    dsimp only [picked]
    rw [dif_pos hp]
    exact ((D.data.phased p hp).2.2.2).choose_spec
  exact ControlledMiddleContinuingCatalogue.exists_activeSingletonPhase hP M hM movie A I raw own picked boxes physical
    S clip upper r pad window time height C mesh fine registeredGap loss bound earlyGap D
    minimum spineMinimum capMinimum physicalBound spineNativeCount spineForeignCount nativeCount carrierCount
    oldBound oldClear guard width normalSize hC hFine hDiv hTime hLateral hOrder solve hSourceCount hForeignCount
    hNativeCount hCarrierCount hPad hGap hRegisteredGuard hRegisteredClip hRegisteredZero hNormal hTransverse
    hBoxNest hBoxSize hBoxWalls hBoxPair hBoxClip hClip hClipWalls hClipSpineWalls hClipPair
    hPhysicalSub hPatch hCharge hPicked

end ContinuousRectangleTilings
