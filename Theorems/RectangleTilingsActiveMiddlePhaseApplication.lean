import Theorems.RectangleTilingsControlledMiddleContinuingCatalogue
import Theorems.RectangleTilingsPhaseTerminalExtension
import Theorems.RectangleTilingsCollectorPhaseForeignRegistry
import Theorems.RectangleTilingsActualSpineSingletonPlan
import Theorems.RectangleTilingsActualSpineRestoreGroupedPhysical
import Theorems.RectangleTilingsReindexedWindowCapReadback
import Theorems.RectangleTilingsUniformFourPhaseSpine

/-! The actual counted spine and target-block geometry for one middle
collector phase. All foreign keys are original continuing/terminal tags.
The only supplied positive patch restores real grouped physical rooms;
the native cap-and-middle filler itself is constructed by the spine. -/

set_option autoImplicit false
set_option maxHeartbeats 20000000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical

theorem ControlledMiddleContinuingCatalogue.exists_activeSingletonPhase
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {ε υ τ : Type} [Fintype υ] (movie : Fin 4) (A : HalfOpenLatticeBox 3)
    (I : Finset ε) (raw : ε → HalfOpenLatticeBox 3) (own helper : ε → Fin 3)
    (boxes : υ → HalfOpenLatticeBox 3) (physical : Finset (Site 3))
    (S : Finset τ) (clip : τ → PeriodicMovieClip M movie) (upper : τ → Bool)
    (r : CollectorPhaseGroup M) (pad : ℕ) (window : SelectedLiteralPhaseWindow A r pad)
    (time : ℤ) (height C mesh fine registeredGap loss bound earlyGap : ℕ)
    (D : ControlledMiddleContinuingCatalogue P M movie A I raw own
      (Finset.univ.disjSum (S.filter (fun p => (clip p).phaseGroup = r))) (Sum.elim boxes (fun p => (clip p).footprint)) r window time height
      C fine registeredGap loss bound earlyGap)
    (minimum spineMinimum capMinimum physicalBound spineNativeCount spineForeignCount
      nativeCount carrierCount oldBound oldClear : ℕ) (guard width normalSize : ℤ)
    (hC : 0 < C) (hFine : 0 < fine) (hDiv : C ∣ fine)
    (hTime : ((2 * mesh + 6 * C + 1 : ℕ) : ℤ) ≤ height)
    (hLateral : ∀ j ≠ r.1, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ A.upper j - A.lower j)
    (hOrder : ∀ j, A.lower j ≤ A.upper j)
    (solve : ProjectedPhaseSpineAt (phaseNativePalette P movie r.1) M fine spineMinimum capMinimum
      physicalBound (max (bound + loss + loss) oldBound) (pad + (M : ℕ)) spineNativeCount spineForeignCount
      earlyGap guard width normalSize)
    (hSourceCount : Fintype.card υ ≤ spineNativeCount)
    (hForeignCount : I.card + S.card ≤ spineForeignCount)
    (hNativeCount : 8 * (spineNativeCount + 8) + 1 + spineNativeCount + 32 ≤ nativeCount)
    (hCarrierCount : I.card + S.card ≤ carrierCount) (hPad : capMinimum ≤ pad)
    (hGap : 3 * mesh + 3 * C + 1 + oldClear ≤ earlyGap)
    (hRegisteredGuard : guard ≤ (registeredGap : ℤ))
    (hRegisteredClip : 3 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ) ≤ registeredGap)
    (hRegisteredZero : (0 : ℤ) ≤ registeredGap)
    (hNormal : normalSize ≤ window.finish - window.start)
    (hTransverse : ∀ j ≠ r.1, width ≤ A.upper j - A.lower j)
    (hBoxNest : ∀ i, (boxes i).IsNestedIn A)
    (hBoxSize : ∀ i j, (spineMinimum : ℤ) ≤ (boxes i).upper j - (boxes i).lower j ∧
      (boxes i).upper j - (boxes i).lower j ≤ (physicalBound : ℤ))
    (hBoxWalls : ∀ i j, ((boxes i).lower j = A.lower j ∨ guard ≤ (boxes i).lower j - A.lower j) ∧
      ((boxes i).upper j = A.upper j ∨ guard ≤ A.upper j - (boxes i).upper j))
    (hBoxPair : Pairwise fun i k => (boxes i).SeparatedBy (boxes k) guard)
    (hBoxClip : ∀ i p, p ∈ (S.filter (fun p => (clip p).phaseGroup = r)) → (boxes i).SeparatedBy (clip p).footprint guard)
    (hClip : ∀ p ∈ (S.filter (fun p => (clip p).phaseGroup = r)), (clip p).footprint.IsNestedIn A ∧
      (time ≤ (clip p).start ∧ (clip p).start + ((clip p).width : ℤ) ≤ time + (height : ℤ)) ∧
      (if upper p then (clip p).start + ((clip p).width : ℤ) = time + (height : ℤ) else (clip p).start = time) ∧
      (minimum ≤ (clip p).width ∧ (clip p).width ≤ oldBound) ∧
      (∀ j ≠ (clip p).normal, (minimum : ℤ) ≤ (clip p).footprint.upper j - (clip p).footprint.lower j ∧
        (clip p).footprint.upper j - (clip p).footprint.lower j ≤ (oldBound : ℤ)) ∧
      (∀ j ≠ (clip p).normal, A.lower j + (oldClear : ℤ) ≤ (clip p).footprint.lower j ∧
        (clip p).footprint.upper j + (oldClear : ℤ) ≤ A.upper j))
    (hClipWalls : ∀ p ∈ (S.filter (fun p => (clip p).phaseGroup = r)), (clip p).NormalWallMargins (extrudedBox movie time height A) (pad + (M : ℕ)))
    (hClipSpineWalls : ∀ p ∈ (S.filter (fun p => (clip p).phaseGroup = r)), ∀ j ≠ (clip p).normal,
      A.lower j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ (clip p).footprint.lower j ∧
        (clip p).footprint.upper j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ A.upper j)
    (hClipPair : ((S.filter (fun p => (clip p).phaseGroup = r)) : Set τ).Pairwise fun p q => upper p = upper q →
      (clip p).footprint.SeparatedBy (clip q).footprint
        (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ) + (oldClear : ℤ)))
    (hPhysicalSub : physical ⊆ Finset.univ.biUnion (fun i => (boxes i).finsetCells))
    (hPatch : FiniteRegionTiling (deleteAxisPalette P movie)
      ((Finset.univ.biUnion fun i => (boxes i).finsetCells) \ physical))
    (hCharge : finiteRegionCharge (deleteAxisPalette P movie) (A.finsetCells \ physical) = 0)
    (hHelper : ∀ p ∈ I, helper p ≠ r.1 ∧
      (M : ℤ) ∣ (D.data.E p).upper (helper p) - (D.data.E p).lower (helper p)) :
    ∃ F : SingletonParkedCollectorPhase P M movie A physical (I.biUnion fun p => (raw p).finsetCells)
      S clip upper time height r minimum nativeCount carrierCount oldBound oldClear C mesh,
      FiniteRegionTiling (deleteAxisPalette P movie) F.nativeComplement := by
  let T := (S.filter (fun p => (clip p).phaseGroup = r))
  let e := phaseNativeCoordinates movie r.1
  let grouped := Finset.univ.biUnion (fun i => (boxes i).finsetCells)
  let outside := I.biUnion (fun p => (D.data.E p).finsetCells)
  have h0 : e 0 = r.1 := phaseNativeCoordinates_zero movie r.1
  have hOldE (i : υ) (p : ε) (hp : p ∈ I) : (boxes i).SeparatedBy (D.data.E p) guard :=
    (D.data.avoids p hp (.inl i) (Finset.inl_mem_disjSum.mpr (Finset.mem_univ i))).symm.lower_gap hRegisteredGuard
  have hPairE : (I : Set ε).Pairwise fun p q => (D.data.E p).SeparatedBy (D.data.E q) 1 := by
    intro p hp q hq hne
    exact (D.data.pair hp hq hne).lower_gap (by have hc := Int.natCast_nonneg C; omega)
  have hEndWidth (p : τ) (hp : p ∈ T) (j : Fin 3) (hj : j ≠ (clip p).normal) :
      (clip p).footprint.upper j - (clip p).footprint.lower j ≤ ((max (bound + loss + loss) oldBound : ℕ) : ℤ) :=
    ((hClip p hp).2.2.2.2.1 j hj).2.trans (Int.ofNat_le.mpr (le_max_right _ _))
  have inputs := projectedPhaseInputs_of_collectorForeign A boxes I D.data.E T (fun p => (clip p).footprint)
    (fun p => (clip p).normal) r.1 e h0 own helper window.start window.finish A.lower M fine spineMinimum
    physicalBound (max (bound + loss + loss) oldBound) earlyGap guard width normalSize hOrder
    window.startInside window.finishInside (window.finishPhase.trans window.startPhase.symm) hNormal hTransverse
    hBoxNest hBoxSize hBoxWalls hBoxPair hOldE hBoxClip (fun p hp => (D.data.phased p hp).1)
    (fun p hp => (hClip p hp).1)
    (fun p hp j hj => (D.short_width p hp j hj).trans (Int.ofNat_le.mpr (le_max_left _ _)))
    hEndWidth D.short_walls hClipSpineWalls hHelper hPairE D.data.grid D.cap
  obtain ⟨_, _, _, hCapLo, hCapHi, hCaps⟩ := window.reindexedCapReadback e h0
  have hCap (b : Bool) : phaseCapSideDepth (A.reindex e) window.start window.finish b = 0 ∨
      capMinimum ≤ phaseCapSideDepth (A.reindex e) window.start window.finish b :=
    (hCaps b).imp_right (hPad.trans ·)
  have hGroupedIn : grouped ⊆ A.finsetCells := by
    intro u hu
    obtain ⟨i, _, hu⟩ := Finset.mem_biUnion.mp hu
    exact (hBoxNest i).finsetCells_subset hu
  have hAway : Disjoint outside grouped := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨i, _, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp
      ((D.data.avoids p hp (.inl i) (Finset.inl_mem_disjSum.mpr (Finset.mem_univ i))).disjoint_finsetCells hRegisteredZero) hu hv
  have hGroupedCharge := grouped_physical_complement_charge_zero hPhysicalSub hGroupedIn hCharge hPatch
  have hNorm := (finiteRegionCharge_reindex_zero_iff e (deleteAxisPalette P movie) (A.finsetCells \ grouped)).mpr hGroupedCharge
  rw [reindexRegion_sdiff, ← HalfOpenLatticeBox.reindex_finsetCells, ← collectorPhaseRaw_reindex e boxes] at hNorm
  have hRegistryCount : (I.disjSum T).card ≤ spineForeignCount := by
    rw [Finset.card_disjSum]
    exact (Nat.add_le_add_left (Finset.card_filter_le S _) I.card).trans hForeignCount
  obtain ⟨H⟩ := solve (A.reindex e) (fun i => (boxes i).reindex e) (I.disjSum T) (I.disjSum ∅)
    (collectorPhaseForeign e D.data.E (fun p => (clip p).footprint))
    (collectorPhaseForeignNormal e own (fun p => (clip p).normal))
    (Sum.elim (fun p => e.symm (helper p)) (fun _ => 0)) window.start window.finish (A.reindex e).lower
    hSourceCount hRegistryCount hCap hCapLo hCapHi inputs hNorm
  rw [collectorPhaseRaw_reindex, collectorPhaseForeign_reserved] at H
  have hpSub : reindexRegion e physical ⊆ reindexRegion e grouped := Finset.map_subset_map.mpr hPhysicalSub
  have hpAway : Disjoint (reindexRegion e outside) (reindexRegion e grouped) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp hAway ((mem_reindexRegion _ _ _).mp hu) ((mem_reindexRegion _ _ _).mp hv)
  have hpPatch := hPatch.reindex e
  rw [reindexRegion_sdiff] at hpPatch
  let H' := H.restore_physical hpSub hpAway hpPatch
  have hPhysicalE (p : ε) (hp : p ∈ I) : Disjoint physical (D.data.E p).finsetCells := by
    exact (hAway.mono_right hPhysicalSub).symm.mono_right (Finset.subset_biUnion_of_mem (fun p => (D.data.E p).finsetCells) hp)
  have hClipE (p : τ) (hp : p ∈ T) (q : ε) (hq : q ∈ I) :
      (clip p).footprint.SeparatedBy (D.data.E q)
        (3 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ)) :=
    (D.data.avoids q hq (.inr p) (Finset.inr_mem_disjSum.mpr hp)).symm.lower_gap hRegisteredClip
  obtain ⟨plan, hWrap⟩ := H'.nativeFirst_singletonPlan hP M hM movie A r pad window time height minimum
    nativeCount carrierCount oldBound oldClear C mesh fine hC hFine hDiv hTime hLateral hOrder
    physical (I.biUnion fun p => (raw p).finsetCells) I D.data.E T clip upper
    (8 * (spineNativeCount + 8) + 1 + spineNativeCount + 32) earlyGap hNativeCount hGap D.data.phased
    D.data.targetGeometry D.data.pair hClip hClipWalls hClipPair hClipE hCharge hPhysicalE D.data.raw_subset
    D.data.shell ((Nat.add_le_add_left (Finset.card_filter_le S _) I.card).trans hCarrierCount)
  have planFull := plan.extend_terminalSet (window.active_terminalFilter S clip) hCarrierCount
  exact ⟨planFull.asCollectorPhase, planFull.asCollectorPhase_positive hWrap⟩

end ContinuousRectangleTilings
