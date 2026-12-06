import Theorems.RectangleTilingsActualStationaryPhaseStrip
import Theorems.RectangleTilingsContinuingPlateCapCharge
import Theorems.RectangleTilingsPhaseCollectorAssembly

/-! Join a literal positive movie wrapper to the projected phase
blocks, retaining the original physical columns and old channels. -/

set_option autoImplicit false
set_option maxHeartbeats 4250000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.tile_literalWrappedPhase_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {ι κ ρ : Type} (I : Finset ι) (C : ι → HalfOpenLatticeBox 3)
    (A : HalfOpenLatticeBox 3) (movie : Fin 4) (axis : Fin 3)
    (time : ℤ) (height : ℕ) (hHeight : (M : ℕ) ∣ height)
    (start : ℤ) (n : ℕ) (hStart : A.lower axis ≤ start)
    (hFinish : start + ((n * (M : ℕ) : ℕ) : ℤ) ≤ A.upper axis)
    (hOrdered : ∀ j, A.lower j ≤ A.upper j)
    (middle physical : Finset (Site 3)) (J : Finset ρ) (E : ρ → HalfOpenLatticeBox 3)
    (S : Finset κ) (clip : κ → PeriodicMovieClip M movie) :
    let target := movie.succAbove axis
    let finish := start + ((n * (M : ℕ) : ℕ) : ℤ)
    let ambient := extrudedBox movie time height A
    let lifted (p : ι) := extrudedBox movie time height (C p)
    let lower (p : ι) := max start ((lifted p).lower target)
    let upper (p : ι) := min finish ((lifted p).upper target)
    let projected (p : ι) := projectedLatticeBox (phaseNormalClip (lifted p) target start finish) target
    let wrapper := phaseCapCells A axis start finish ∪ middle
    let foreign := J.biUnion (fun p => (E p).finsetCells)
    let group := S.filter fun p => (clip p).axis = target ∧ (clip p).normalStart ≡ start [ZMOD (M : ℤ)]
    let terminal := group.biUnion (fun p => extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells)
    let z (k : ℕ) := start + ((k * (M : ℕ) : ℕ) : ℤ)
    let oldAt (k : ℕ) := I.filter fun p => lower p ≤ z k ∧ z k + (M : ℤ) ≤ upper p
    let terminalAt (k : ℕ) := group.filter fun p => (clip p).normalStart ≤ z k ∧
      z k < (clip p).normalStart + ((clip p).normalLength : ℤ)
    let free (k : ℕ) := (projectedLatticeBox ambient target).finsetCells \ (oldAt k).biUnion (fun p => (projected p).finsetCells)
    let ports (k : ℕ) := (terminalAt k).biUnion (fun p => (clip p).crossSection)
    middle ⊆ (A.axisSlab axis start finish).finsetCells →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) middle = 0 →
    physical ⊆ wrapper →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ physical) = 0 →
    Disjoint physical foreign →
    (∀ p ∈ J, (E p).IsNestedIn A) →
    (∀ p ∈ J, ∃ j ≠ axis, (M : ℤ) ∣ (E p).upper j - (E p).lower j) →
    ((J : Set ρ).PairwiseDisjoint fun p => (E p).finsetCells) →
    Disjoint middle foreign →
    (I.biUnion fun p => (C p).finsetCells) = wrapper ∪ foreign →
    (∀ p ∈ I, lower p ≡ start [ZMOD (M : ℤ)] ∧ upper p ≡ start [ZMOD (M : ℤ)]) →
    ((S : Set κ).PairwiseDisjoint fun p => extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells) →
    finiteRegionCharge P (S.biUnion fun p => extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells) = 0 →
    terminal ⊆ extrudedRegion movie time height (A.finsetCells \ (wrapper ∪ foreign)) →
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) ((wrapper \ physical) \ foreign) →
    (∀ k < n, finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P target) (free k \ ports k) = 0 →
      FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P target) (free k \ ports k)) →
    FiniteRegionTiling P (ambient.finsetCells \
      ((terminal ∪ extrudedRegion movie time height foreign) ∪ extrudedRegion movie time height physical)) := by
  classical
  intro target finish ambient lifted lower upper projected wrapper foreign group terminal z oldAt terminalAt free ports
    hMid hMidQ hPhys hRaw hPF hNest hPeriod hApart hMF hCatalogue hAligned hClips hCharge hFit hWrap hFill
  let Q := ContinuousRectangleTilings.deleteAxisPalette P movie
  have hQM (R : Box 3) (hR : R ∈ Q) (j : Fin 3) : (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact hM T hT (movie.succAbove j)
  have hWin : start ≤ finish := by
    dsimp only [finish]
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hCollision : finiteRegionCharge Q (wrapper ∩ foreign) = 0 :=
    (hP.deleteAxisPalette movie).phaseWrapper_inter_periodicPlateFamily_zero_three M hQM A E J
      axis start finish hWin middle hNest hPeriod hApart hMF
  have hDirect : Disjoint terminal (extrudedRegion movie time height wrapper) := by
    refine Finset.disjoint_left.mpr ?_
    intro u hu hv
    have hN := (mem_extrudedRegion movie time height _ u).mp (hFit hu)
    have hW := (mem_extrudedRegion movie time height _ u).mp hv
    exact (Finset.mem_sdiff.mp hN.2.2).2 (Finset.mem_union_left _ hW.2.2)
  have hStrip := hP.tile_literalPhase_of_stationarySlices_four M hM I C A movie axis time height hHeight
    start n hStart hFinish S clip hAligned hClips hCharge (by rwa [hCatalogue]) hFill
  change FiniteRegionTiling P (extrudedRegion target start (n * (M : ℕ))
    (projectedLatticeBox ambient target).finsetCells \
      ((extrudedRegion movie time height (I.biUnion fun p => (C p).finsetCells)).filter
        (fun u => start ≤ u target ∧ u target < finish) ∪ terminal)) at hStrip
  rw [hCatalogue] at hStrip
  exact hP.finish_phaseCollector_with_caps_four movie axis M hM A time height hHeight start n hStart hFinish
    hOrdered middle physical foreign terminal hMid hMidQ hPhys hRaw hPF hCollision hDirect (fun _ => hWrap) hStrip

end ContinuousRectangleTilings