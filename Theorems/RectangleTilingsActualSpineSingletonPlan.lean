import Theorems.RectangleTilingsUniformProjectedPhaseSpine
import Theorems.RectangleTilingsPositiveSpineCollectorPhase

/-! Apply the constructed, counted positive spine to the literal
parked collector. The tagged registry includes both the unchanged
continuing boxes and original terminal footprints before W is selected.
-/

set_option autoImplicit false
set_option maxHeartbeats 18000000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical

private abbrev actualSpineNativeEquiv (movie : Fin 4) (axis : Fin 3) : Fin 3 ≃ Fin 3 :=
  phaseNativeFirstEquiv axis
    (phaseLateralEquiv movie axis (phaseMovieFirstEquiv movie axis) (phaseMovieFirstEquiv_spec movie axis))

theorem ActualPositivePhaseSpine.nativeFirst_singletonPlan
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (A : HalfOpenLatticeBox 3) (r : CollectorPhaseGroup M) (pad : ℕ)
    (window : SelectedLiteralPhaseWindow A r pad) (time : ℤ)
    (height minimum nativeCount carrierCount oldBound oldClear C mesh fine : ℕ)
    (hC : 0 < C) (hFine : 0 < fine) (hDiv : C ∣ fine)
    (hTime : ((2 * mesh + 6 * C + 1 : ℕ) : ℤ) ≤ height)
    (hLateral : ∀ j ≠ r.1, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ A.upper j - A.lower j)
    (hA : ∀ j, A.lower j ≤ A.upper j)
    {ε τ : Type} (physical raw : Finset (Site 3)) (J : Finset ε) (E : ε → HalfOpenLatticeBox 3)
    (S : Finset τ) (clip : τ → PeriodicMovieClip M movie) (upper : τ → Bool) (count earlyGap : ℕ)
    (spine : ActualPositivePhaseSpine
      (reindexPalette (actualSpineNativeEquiv movie r.1) (deleteAxisPalette P movie))
      (A.reindex (actualSpineNativeEquiv movie r.1)) window.start window.finish M fine
      (A.reindex (actualSpineNativeEquiv movie r.1)).lower
      (reindexRegion (actualSpineNativeEquiv movie r.1) physical)
      (reindexRegion (actualSpineNativeEquiv movie r.1) (J.biUnion fun p => (E p).finsetCells))
      (J.disjSum S)
      (Sum.elim (fun p => (E p).reindex (actualSpineNativeEquiv movie r.1))
        (fun p => (clip p).footprint.reindex (actualSpineNativeEquiv movie r.1))) count earlyGap) :
    count ≤ nativeCount → 3 * mesh + 3 * C + 1 + oldClear ≤ earlyGap →
    (∀ p ∈ J, (E p).IsNestedIn A ∧
      max window.start ((E p).lower r.1) ≡ window.start [ZMOD (M : ℤ)] ∧
      min window.finish ((E p).upper r.1) ≡ window.start [ZMOD (M : ℤ)] ∧
      ∃ j ≠ r.1, (M : ℤ) ∣ (E p).upper j - (E p).lower j) →
    (∀ p ∈ J, (E p).IsNestedIn A ∧
      (∀ j ≠ r.1, (C : ℤ) ≤ (E p).upper j - (E p).lower j) ∧
      (∀ j ≠ r.1, ((E p).lower j = A.lower j ∨ 4 * (C : ℤ) ≤ (E p).lower j - A.lower j) ∧
        ((E p).upper j = A.upper j ∨ 4 * (C : ℤ) ≤ A.upper j - (E p).upper j)) ∧
      (∀ j ≠ r.1, A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j)) →
    ((J : Set ε).Pairwise fun p q => (E p).SeparatedBy (E q) (6 * (C : ℤ) + 1)) →
    (∀ p ∈ S, (clip p).footprint.IsNestedIn A ∧
      (time ≤ (clip p).start ∧ (clip p).start + ((clip p).width : ℤ) ≤ time + (height : ℤ)) ∧
      (if upper p then (clip p).start + ((clip p).width : ℤ) = time + (height : ℤ) else (clip p).start = time) ∧
      (minimum ≤ (clip p).width ∧ (clip p).width ≤ oldBound) ∧
      (∀ j ≠ (clip p).normal, (minimum : ℤ) ≤ (clip p).footprint.upper j - (clip p).footprint.lower j ∧
        (clip p).footprint.upper j - (clip p).footprint.lower j ≤ (oldBound : ℤ)) ∧
      (∀ j ≠ (clip p).normal, A.lower j + (oldClear : ℤ) ≤ (clip p).footprint.lower j ∧
        (clip p).footprint.upper j + (oldClear : ℤ) ≤ A.upper j)) →
    (∀ p ∈ S, (clip p).NormalWallMargins (extrudedBox movie time height A) (pad + (M : ℕ))) →
    ((S : Set τ).Pairwise fun p q => upper p = upper q →
      (clip p).footprint.SeparatedBy (clip q).footprint
        (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ) + (oldClear : ℤ))) →
    (∀ p ∈ S, ∀ q ∈ J, (clip p).footprint.SeparatedBy (E q)
      (3 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ))) →
    finiteRegionCharge (deleteAxisPalette P movie) (A.finsetCells \ physical) = 0 →
    (∀ p ∈ J, Disjoint physical (E p).finsetCells) → raw ⊆ (J.biUnion fun p => (E p).finsetCells) →
    FiniteRegionTiling P (extrudedRegion movie time height ((J.biUnion fun p => (E p).finsetCells) \ raw)) →
    J.card + S.card ≤ carrierCount →
    SingletonParkedPhasePlan P M movie r.1 A time height window.start window.n
      (@Finset.univ spine.key spine.finite) (fun p => (spine.W p).reindex (actualSpineNativeEquiv movie r.1).symm) J E physical raw S clip upper minimum nativeCount carrierCount oldBound oldClear C mesh ∧
    FiniteRegionTiling (deleteAxisPalette P movie)
      (((phaseCapCells A r.1 window.start window.finish ∪
        (@Finset.univ spine.key spine.finite).biUnion (fun p => ((spine.W p).reindex (actualSpineNativeEquiv movie r.1).symm).finsetCells)) \ physical) \ (J.biUnion fun p => (E p).finsetCells)) := by
  let eMovie := phaseMovieFirstEquiv movie r.1
  let f := phaseLateralEquiv movie r.1 eMovie (phaseMovieFirstEquiv_spec movie r.1)
  let e := phaseNativeFirstEquiv r.1 f
  let normalized := A.reindex e
  let padded := J.biUnion fun p => (E p).finsetCells
  intro hCount hGap hEPhase hE hEPair hClip hWalls hClipPair hClipE hCharge hPhysicalE hRaw hShell hCarrierCount
  rcases spine with ⟨ν, inst, F, hCard, hPositive, hClearance⟩
  letI : Fintype ν := inst
  let native : ν → HalfOpenLatticeBox 3 := fun p => (F p).reindex e.symm
  have inverse (B : HalfOpenLatticeBox 3) : (B.reindex e).reindex e.symm = B := by
    apply HalfOpenLatticeBox.ext <;> funext j
    all_goals simp only [HalfOpenLatticeBox.reindex, reindexSite_apply, Equiv.apply_symm_apply]
  have hGapZ : (3 * mesh + 3 * C + 1 + oldClear : ℤ) ≤ earlyGap := by exact_mod_cast hGap
  have hENat : 3 * C + 1 ≤ earlyGap := (show 3 * C + 1 ≤ 3 * mesh + 3 * C + 1 + oldClear by omega).trans hGap
  have hEZ : 3 * (C : ℤ) + 1 ≤ earlyGap := by exact_mod_cast hENat
  have hNativeE (p : ε) (hp : p ∈ J) (q : ν) :
      (E p).SeparatedBy (native q) (3 * (C : ℤ) + 1) := by
    have h := (hClearance (.inl p) (Finset.inl_mem_disjSum.mpr hp) q).reindex e.symm
    change (native q).SeparatedBy (((E p).reindex e).reindex e.symm) (earlyGap : ℤ) at h
    rw [inverse] at h
    exact h.symm.lower_gap hEZ
  have hNativeClip (p : τ) (hp : p ∈ S) (q : ν) :
      (clip p).footprint.SeparatedBy (native q) (3 * (mesh : ℤ) + 3 * (C : ℤ) + 1 + (oldClear : ℤ)) := by
    have h := (hClearance (.inr p) (Finset.inr_mem_disjSum.mpr hp) q).reindex e.symm
    change (native q).SeparatedBy (((clip p).footprint.reindex e).reindex e.symm) (earlyGap : ℤ) at h
    rw [inverse] at h
    exact h.symm.lower_gap (by push_cast at hGapZ; exact hGapZ)
  exact PositivePhaseSpine.nativeFirst_singletonPlan hP M hM movie A r pad window time
    height minimum nativeCount carrierCount oldBound oldClear C mesh fine hC hFine hDiv hTime hLateral hA
    F physical raw J E S clip upper hPositive hEPhase hE hEPair hNativeE hClip hWalls
    hClipPair hClipE hNativeClip hCharge hPhysicalE hRaw hShell (hCard.trans hCount) hCarrierCount

end ContinuousRectangleTilings
