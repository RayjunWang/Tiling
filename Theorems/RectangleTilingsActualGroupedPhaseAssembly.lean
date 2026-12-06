import Theorems.RectangleTilingsActualPhaseStationaryGeometry
import Theorems.RectangleTilingsGroupedTargetBlockFamily
import Theorems.RectangleTilingsRestoredLiteralPhase

/-! Compose the actual cap and middle pieces, aligned continuing plates,
and exact grouped terminal blocks, then restore just the temporary pad. -/

set_option autoImplicit false
set_option maxHeartbeats 8500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem TwoAxisCondition.tile_actualGroupedPhase_restore_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (axis : Fin 3) (A : HalfOpenLatticeBox 3) (time : ℤ) (height : ℕ)
    (hHeight : (M : ℕ) ∣ height) (start : ℤ) (n : ℕ)
    (hStart : A.lower axis ≤ start)
    (hFinish : start + ((n * (M : ℕ) : ℕ) : ℤ) ≤ A.upper axis)
    (hOrder : ∀ j, A.lower j ≤ A.upper j)
    {ι ρ κ : Type} (I : Finset ι) (W : ι → HalfOpenLatticeBox 3)
    (J : Finset ρ) (E : ρ → HalfOpenLatticeBox 3)
    (physical raw : Finset (Site 3)) (S : Finset κ) (clip : κ → PeriodicMovieClip M movie)
    {minimum nativeCount carrierCount oldCount oldBound oldClear C mesh frameBound : ℕ} :
    let target := movie.succAbove axis
    let e := phaseMovieFirstEquiv movie axis
    let ambient := extrudedBox movie time height A
    let base := (projectedLatticeBox ambient target).reindex e
    let finish := start + ((n * (M : ℕ) : ℕ) : ℤ)
    let middle := I.biUnion fun p => (W p).finsetCells
    let wrapper := phaseCapCells A axis start finish ∪ middle
    let padded := J.biUnion fun p => (E p).finsetCells
    let group := S.filter fun p => (clip p).axis = target ∧ (clip p).normalStart ≡ start [ZMOD (M : ℤ)]
    let terminal := group.biUnion (fun p => extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells)
    let z (k : ℕ) := start + ((k * (M : ℕ) : ℕ) : ℤ)
    let lateral (B : HalfOpenLatticeBox 3) := (projectedLatticeBox (extrudedBox movie time height B) target).finsetCells
    let activeW (k : ℕ) := I.filter fun p => (W p).lower axis ≤ z k ∧ z k + (M : ℤ) ≤ (W p).upper axis
    let activeE (k : ℕ) := J.filter fun p => (E p).lower axis ≤ z k ∧ z k + (M : ℤ) ≤ (E p).upper axis
    let stationary (k : ℕ) := ((activeW k).biUnion fun p => lateral (W p)) ∪ (activeE k).biUnion (fun p => lateral (E p))
    let activeS (k : ℕ) := group.filter fun p => (clip p).normalStart ≤ z k ∧
      z k < (clip p).normalStart + ((clip p).normalLength : ℤ)
    let ports (k : ℕ) := (activeS k).biUnion fun p => (clip p).crossSection
    (∀ p ∈ I, (W p).IsNestedIn (A.axisSlab axis start finish) ∧
      (W p).lower axis ≡ start [ZMOD (M : ℤ)] ∧ (W p).upper axis ≡ start [ZMOD (M : ℤ)]) →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) middle = 0 →
    physical ⊆ wrapper →
    physical ⊆ A.finsetCells →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ physical) = 0 →
    Disjoint physical padded →
    (∀ p ∈ J, (E p).IsNestedIn A ∧
      max start ((E p).lower axis) ≡ start [ZMOD (M : ℤ)] ∧
      min finish ((E p).upper axis) ≡ start [ZMOD (M : ℤ)] ∧
      ∃ j ≠ axis, (M : ℤ) ∣ (E p).upper j - (E p).lower j) →
    ((J : Set ρ).PairwiseDisjoint fun p => (E p).finsetCells) →
    Disjoint middle padded →
    ((S : Set κ).PairwiseDisjoint fun p => extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells) →
    finiteRegionCharge P (S.biUnion fun p => extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells) = 0 →
    terminal ⊆ extrudedRegion movie time height (A.finsetCells \ (wrapper ∪ padded)) →
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) ((wrapper \ physical) \ padded) →
    raw ⊆ padded →
    FiniteRegionTiling P (extrudedRegion movie time height (padded \ raw)) →
    (∀ k < n, Nonempty (BoundaryGroupedBlockData minimum nativeCount carrierCount oldCount oldBound oldClear
      C mesh frameBound base (reindexRegion e (stationary k)) (reindexRegion e (ports k)))) →
    (∀ stationary ports : Finset (Site 3),
      BoundaryGroupedBlockData minimum nativeCount carrierCount oldCount oldBound oldClear C mesh frameBound
        base stationary ports →
      finiteRegionCharge (phaseTargetBlockPalette P movie axis) (base.finsetCells \ (stationary ∪ ports)) = 0 →
      FiniteRegionTiling (phaseTargetBlockPalette P movie axis) (base.finsetCells \ (stationary ∪ ports))) →
    FiniteRegionTiling P (extrudedRegion movie time height (A.finsetCells \ (physical ∪ raw)) \ terminal) := by
  intro target e ambient base finish middle wrapper padded group terminal z lateral activeW activeE stationary activeS ports
    hMiddle hMidQ hPhysical hPhysicalA hRaw hAvoid hE hPair hMidE hClips hCharge hFit hWrap hSub hShell hData solve
  let all := ((Finset.univ : Finset Bool).disjSum I).disjSum J
  let cat := phaseStationaryCatalogue A axis start finish W E
  have hFinishPhase : finish ≡ start [ZMOD (M : ℤ)] := by
    have hp : ((n * (M : ℕ) : ℕ) : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _))
    simpa only [finish, add_zero] using (Int.ModEq.refl start).add hp
  have hWindow : start ≤ finish := by dsimp only [finish]; omega
  have hMidSub : middle ⊆ (A.axisSlab axis start finish).finsetCells := by
    exact Finset.biUnion_subset.mpr fun p hp => (hMiddle p hp).1.finsetCells_subset
  have hCatAlign := phaseStationaryCatalogue_aligned_lifted A movie axis time height start finish M I W J E
    hStart hFinish hWindow hFinishPhase
    (fun p hp => by
      obtain ⟨h, hl, hu⟩ := hMiddle p hp
      have hBounds := h axis
      simpa only [HalfOpenLatticeBox.axisSlab, Function.update_self] using
        And.intro hBounds.1 (And.intro hBounds.2.2 (And.intro hl hu)))
    (fun p hp => ⟨(hE p hp).2.1, (hE p hp).2.2.1⟩)
  have hCatUnion := phaseStationaryCatalogue_union A axis start finish I W J E
  have hPos (k : ℕ) (hk : k < n) : z k + (M : ℤ) ≤ finish := by
    have hNat : (k + 1) * (M : ℕ) ≤ n * (M : ℕ) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hk)
    have hInt : (((k + 1) * (M : ℕ) : ℕ) : ℤ) ≤ ((n * (M : ℕ) : ℕ) : ℤ) := Int.ofNat_le.mpr hNat
    rw [Nat.add_mul, Nat.one_mul, Nat.cast_add] at hInt
    dsimp only [z, finish]
    omega
  have hFill := hP.tile_literalWrappedPhase_four M hM all cat A movie axis time height hHeight start n hStart hFinish
    hOrder middle physical J E S clip hMidSub hMidQ hPhysical hRaw hAvoid (fun p hp => (hE p hp).1)
    (fun p hp => (hE p hp).2.2.2) hPair hMidE hCatUnion hCatAlign hClips hCharge hFit hWrap
  have hPhase := hFill (fun k hk hZero => by
    have hz : start ≤ z k := by dsimp only [z]; omega
    have hMask := phaseStationaryCatalogue_active_readback A movie axis time height start finish (z k) (M : ℤ)
      I W J E (Int.ofNat_lt.mpr M.pos) hz (hPos k hk)
    dsimp only [all, cat, finish, z] at hMask hZero ⊢
    rw [hMask] at hZero ⊢
    let residual := ((projectedLatticeBox ambient target).finsetCells \ stationary k) \ ports k
    have hReindex : reindexRegion e residual = base.finsetCells \ (reindexRegion e (stationary k) ∪ reindexRegion e (ports k)) := by
      dsimp only [residual, base]
      rw [reindexRegion_sdiff, reindexRegion_sdiff, ← HalfOpenLatticeBox.reindex_finsetCells]
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    have hChargeLocal := (finiteRegionCharge_reindex_zero_iff e
      (ContinuousRectangleTilings.deleteAxisPalette P target) residual).mpr hZero
    rw [hReindex] at hChargeLocal
    obtain ⟨G⟩ := hData k hk
    have hLocal := solve (reindexRegion e (stationary k)) (reindexRegion e (ports k)) G hChargeLocal
    rw [← hReindex] at hLocal
    change FiniteRegionTiling
      (ContinuousRectangleTilings.reindexPalette e (ContinuousRectangleTilings.deleteAxisPalette P target))
        (reindexRegion e residual) at hLocal
    have hBack := hLocal.reindex e.symm
    simpa only [reindexPalette_symm_reindex, reindexRegion_symm_reindex] using hBack)
  have hPadded : padded ⊆ A.finsetCells := Finset.biUnion_subset.mpr fun p hp => (hE p hp).1.finsetCells_subset
  have hFitRaw : terminal ⊆ extrudedRegion movie time height (A.finsetCells \ (physical ∪ padded)) := by
    intro u hu
    obtain ⟨hl, hh, hBase⟩ := (mem_extrudedRegion _ _ _ _ u).mp (hFit hu)
    refine (mem_extrudedRegion _ _ _ _ u).mpr ⟨hl, hh, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hBase).1, ?_⟩⟩
    intro hx
    exact (Finset.mem_sdiff.mp hBase).2 ((Finset.mem_union.mp hx).elim
      (fun h => Finset.mem_union_left _ (hPhysical h)) (Finset.mem_union_right _))
  have hActual : FiniteRegionTiling P (extrudedRegion movie time height A.finsetCells \
      ((terminal ∪ extrudedRegion movie time height padded) ∪ extrudedRegion movie time height physical)) := by
    rw [extrudedRegion_box]
    exact hPhase
  exact FiniteRegionTiling.restore_literalPhase_padding_four movie time height A.finsetCells physical raw padded terminal
    hSub hPhysicalA hPadded hFitRaw hAvoid.symm hShell hActual

end ContinuousRectangleTilings

