import Theorems.RectangleTilingsPositiveSpineSingletonBlocks
import Theorems.RectangleTilingsPositiveSpineLiteralMetadata
import Theorems.RectangleTilingsSingletonParkedPhaseSolver
import Theorems.RectangleTilingsSelectedLiteralPhaseWindow

/-! Assemble the actual singleton parked collector plan from a positive
normalized spine.  Native topology, regular grids, original physical
ownership and the positive native cap-and-middle complement are all
read from that same spine; no projected filler is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 16000000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical

theorem PositivePhaseSpine.nativeFirst_singletonPlan
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (A : HalfOpenLatticeBox 3) (r : CollectorPhaseGroup M) (pad : ℕ)
    (window : SelectedLiteralPhaseWindow A r pad) (time : ℤ)
    (height minimum nativeCount carrierCount oldBound oldClear C mesh fine : ℕ)
    (hC : 0 < C) (hFine : 0 < fine) (hDiv : C ∣ fine)
    (hTime : ((2 * mesh + 6 * C + 1 : ℕ) : ℤ) ≤ height)
    (hLateral : ∀ j ≠ r.1, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ A.upper j - A.lower j)
    (hA : ∀ j, A.lower j ≤ A.upper j) :
    let eMovie := phaseMovieFirstEquiv movie r.1
    let f := phaseLateralEquiv movie r.1 eMovie (phaseMovieFirstEquiv_spec movie r.1)
    let e := phaseNativeFirstEquiv r.1 f
    let normalized := A.reindex e
    ∀ {ν ε τ : Type} [Fintype ν] (F : ν → HalfOpenLatticeBox 3)
      (physical raw : Finset (Site 3)) (J : Finset ε) (E : ε → HalfOpenLatticeBox 3)
      (S : Finset τ) (clip : τ → PeriodicMovieClip M movie) (upper : τ → Bool),
    let native := fun p => (F p).reindex e.symm
    let padded := J.biUnion fun p => (E p).finsetCells
    PositivePhaseSpine (reindexPalette e (deleteAxisPalette P movie)) normalized
      window.start window.finish M fine normalized.lower (reindexRegion e physical) (reindexRegion e padded) F →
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
    (∀ p ∈ J, ∀ q, (E p).SeparatedBy (native q) (3 * (C : ℤ) + 1)) →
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
    (∀ p ∈ S, ∀ q, (clip p).footprint.SeparatedBy (native q)
      (3 * (mesh : ℤ) + 3 * (C : ℤ) + 1 + (oldClear : ℤ))) →
    finiteRegionCharge (deleteAxisPalette P movie) (A.finsetCells \ physical) = 0 →
    (∀ p ∈ J, Disjoint physical (E p).finsetCells) → raw ⊆ padded →
    FiniteRegionTiling P (extrudedRegion movie time height (padded \ raw)) →
    Fintype.card ν ≤ nativeCount → J.card + S.card ≤ carrierCount →
    SingletonParkedPhasePlan P M movie r.1 A time height window.start window.n
      Finset.univ native J E physical raw S clip upper minimum nativeCount carrierCount oldBound oldClear C mesh ∧
    FiniteRegionTiling (deleteAxisPalette P movie)
      (((phaseCapCells A r.1 window.start window.finish ∪
        Finset.univ.biUnion (fun p => (native p).finsetCells)) \ physical) \ padded) := by
  intro eMovie f e normalized ν ε τ inst F physical raw J E S clip upper native padded
    spine hEPhase hE hEPair hENative hClip hWalls hClipPair hClipE hClipNative hCharge hPhysicalE hRaw hShell hNativeCount hCarrierCount
  obtain ⟨hNative, hPhysical, hPhysicalA⟩ := PositivePhaseSpine.nativeFirst_literalMetadata r.1 f A
    window.start window.finish M fine physical (reindexRegion e padded) F spine
  have hWrap := PositivePhaseSpine.nativeFirst_positive_readback r.1 f A window.start window.finish
    M fine physical padded F spine
  have hM3 (R : Box 3) (hR : R ∈ deleteAxisPalette P movie) (j : Fin 3) : (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact hM T hT (movie.succAbove j)
  have hNativeCharge := (hP.deleteAxisPalette movie).phaseAlignedBoxUnion_charge_zero_three M hM3
    Finset.univ native r.1 window.start (fun p _ => (hNative p).2)
  have hMidE : Disjoint (Finset.univ.biUnion fun p => (native p).finsetCells) padded := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨p, hp, hE⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp ((hENative p hp q).disjoint_finsetCells (by positivity)) hE hq
  have hPhysE : Disjoint physical padded := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp (hPhysicalE p hp) hu hv
  have hTerminalMid (p : τ) (hp : p ∈ S) :
      Disjoint (clip p).footprint.finsetCells (Finset.univ.biUnion fun q => (native q).finsetCells) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨q, _, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp ((hClipNative p hp q).disjoint_finsetCells (by positivity)) hu hv
  have hTerminalE (p : τ) (hp : p ∈ S) : Disjoint (clip p).footprint.finsetCells padded := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp ((hClipE p hp q hq).disjoint_finsetCells (by positivity)) hu hv
  have hFits := window.terminal_fits time height S clip
    (Finset.univ.biUnion fun p => (native p).finsetCells) padded
    (fun p hp => ⟨(hClip p hp).1, (hClip p hp).2.1⟩) hWalls
    (fun p hp _ => hTerminalMid p hp) (fun p hp _ => hTerminalE p hp)
  have hBlocks := PositivePhaseSpine.nativeFirst_singletonParkedBlocks movie r.1 A window.start time M window.n
    height minimum oldBound oldClear C mesh fine hC hFine hDiv hTime hLateral F
    (reindexRegion e physical) (reindexRegion e padded) J E S clip upper spine
    hE hEPair hENative hClip hClipPair hClipE hClipNative
  refine ⟨{
    start_inside := window.startInside
    finish_inside := window.finishInside
    ordered := hA
    native := fun p _ => hNative p
    native_charge := hNativeCharge
    physical_wrapper := hPhysical
    physical_inside := hPhysicalA
    ambient_charge := hCharge
    physical_foreign := hPhysE
    foreign := hEPhase
    foreign_pair := fun p hp q hq hne => (hEPair hp hq hne).disjoint_finsetCells (by positivity)
    middle_foreign := hMidE
    terminal_fits := hFits
    raw_subset := hRaw
    shell := hShell
    native_count := by simpa only [Finset.card_univ] using hNativeCount
    carrier_count := hCarrierCount
    blocks := hBlocks }, hWrap⟩

end ContinuousRectangleTilings
