import Theorems.RectangleTilingsSingleMoveExterior
import Theorems.RectangleTilingsSingleMovePhaseReadback
import Theorems.RectangleTilingsActualProjectedPhaseAssembly
import Theorems.RectangleTilingsGroupedTargetBlockFamily

/-! Lift the fixed-mesh one-channel movement through the actual
normal blocks of a phase. The moving ports retain their full original
support, and the positive shell restores the literal continuing lanes. -/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

structure SingleMoveBlockGeometry
    (minimum bound gap depth mesh : ℕ) (time : ℤ) (height : ℕ)
    (region : Finset (Site 3)) (input output : HalfOpenLatticeBox 3) (active : Prop) where
  chart : ExteriorFatChart (mesh : ℤ) region
  start : Fin chart.count
  finish : Fin chart.count
  full : ∀ v, (chart.cell v).lower 0 = time ∧ (chart.cell v).upper 0 = time + (height : ℤ)
  terminalSep : input.SeparatedBy output (gap : ℤ)
  terminal : ∀ b : Bool, active →
    let B := chart.cell (if b then finish else start)
    let H := if b then output else input
    H.IsNestedIn B ∧
      (∀ j, (minimum : ℤ) ≤ H.upper j - H.lower j ∧ H.upper j - H.lower j ≤ (bound : ℤ)) ∧
      ((H.lower 0 = B.lower 0 ∨ (gap : ℤ) ≤ H.lower 0 - B.lower 0) ∧
        (H.upper 0 = B.upper 0 ∨ (gap : ℤ) ≤ B.upper 0 - H.upper 0)) ∧
      (∀ j ≠ 0, B.lower j + (depth : ℤ) ≤ H.lower j ∧ H.upper j + (depth : ℤ) ≤ B.upper j)

theorem TwoAxisCondition.exists_singleMovePhase_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) (rAxis : Fin 3) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
    ∀ bound : ℕ, ∃ gap depth mesh : ℕ, 0 < mesh ∧
    ∀ {r : CollectorPhaseGroup M} {pad : ℕ}
      (hr : r.1 = rAxis) (A : HalfOpenLatticeBox 3) (window : SelectedLiteralPhaseWindow A r pad)
      (time : ℤ) (height : ℕ) (source : PeriodicMovieClip M movie)
      (shift : Site 3) (before after : ℕ)
      {ι ρ : Type} (I : Finset ι) (W : ι → HalfOpenLatticeBox 3)
      (J : Finset ρ) (E : ρ → HalfOpenLatticeBox 3) (physical raw : Finset (Site 3)),
    let target := movie.succAbove r.1
    let base := projectedLatticeBox (extrudedBox movie time height A) target
    let e := phaseMovieFirstEquiv movie r.1
    let L := source.atFace time before
    let R := (source.translateFootprint shift).atFace (time + (height : ℤ) - (after : ℤ)) after
    let clip (p : Bool) := if p then R else L
    let middle := I.biUnion fun p => (W p).finsetCells
    let padded := J.biUnion fun p => (E p).finsetCells
    let wrapper := phaseCapCells A r.1 window.start window.finish ∪ middle
    let z (k : ℕ) := window.start + ((k * (M : ℕ) : ℕ) : ℤ)
    let lateral (B : HalfOpenLatticeBox 3) := (projectedLatticeBox (extrudedBox movie time height B) target).finsetCells
    let activeW (k : ℕ) := I.filter fun p => (W p).lower r.1 ≤ z k ∧ z k + (M : ℤ) ≤ (W p).upper r.1
    let activeE (k : ℕ) := J.filter fun p => (E p).lower r.1 ≤ z k ∧ z k + (M : ℤ) ≤ (E p).upper r.1
    let stationary (k : ℕ) := ((activeW k).biUnion fun p => lateral (W p)) ∪ (activeE k).biUnion (fun p => lateral (E p))
    let active (k : ℕ) := source.normalStart ≤ z k ∧ z k < source.normalStart + (source.normalLength : ℤ)
    let input := (projectedLatticeBox L.box target).reindex e
    let output := (projectedLatticeBox R.box target).reindex e
    (M : ℕ) ∣ height → (∀ j, A.lower j ≤ A.upper j) →
    source.phaseGroup = r → (∀ j, (M : ℤ) ∣ shift j) → shift source.normal = 0 →
    (M : ℕ) ∣ before + after → before + after ≤ height →
    (∀ p : Bool, (clip p).footprint.IsNestedIn A) →
    (∀ p : Bool, (clip p).NormalWallMargins (extrudedBox movie time height A) (pad + (M : ℕ))) →
    (∀ p : Bool, Disjoint (clip p).footprint.finsetCells middle ∧ Disjoint (clip p).footprint.finsetCells padded) →
    (∀ p ∈ I, (W p).IsNestedIn (A.axisSlab r.1 window.start window.finish) ∧
      (W p).lower r.1 ≡ window.start [ZMOD (M : ℤ)] ∧ (W p).upper r.1 ≡ window.start [ZMOD (M : ℤ)]) →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) middle = 0 →
    physical ⊆ wrapper → physical ⊆ A.finsetCells →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ physical) = 0 →
    Disjoint physical padded →
    (∀ p ∈ J, (E p).IsNestedIn A ∧
      max window.start ((E p).lower r.1) ≡ window.start [ZMOD (M : ℤ)] ∧
      min window.finish ((E p).upper r.1) ≡ window.start [ZMOD (M : ℤ)] ∧
      ∃ j ≠ r.1, (M : ℤ) ∣ (E p).upper j - (E p).lower j) →
    ((J : Set ρ).PairwiseDisjoint fun p => (E p).finsetCells) → Disjoint middle padded →
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) ((wrapper \ physical) \ padded) →
    raw ⊆ padded → FiniteRegionTiling P (extrudedRegion movie time height (padded \ raw)) →
    (∀ k < window.n, Nonempty (SingleMoveBlockGeometry minimum bound gap depth mesh time height
      (reindexRegion e (base.finsetCells \ stationary k)) input output (active k))) →
    FiniteRegionTiling P (extrudedRegion movie time height (A.finsetCells \ (physical ∪ raw)) \ (L.movieCells ∪ R.movieCells)) := by
  classical
  let Q := phaseTargetBlockPalette P movie rAxis
  have hQ : TwoAxisCondition Q :=
    (hP.deleteAxisPalette (movie.succAbove rAxis)).reindexPalette (phaseMovieFirstEquiv movie rAxis)
  obtain ⟨D, hD, select⟩ := hQ.exists_singleMoveExterior_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  have hQM (B : Box 3) (hB : B ∈ Q) (j : Fin 3) : (B j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨C, hC, rfl⟩ := Finset.mem_map.mp hB
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hC
    exact hM T hT ((movie.succAbove rAxis).succAbove (phaseMovieFirstEquiv movie rAxis j))
  obtain ⟨minimum, _, hm, _, _, select⟩ := select M hQM hDM
  refine ⟨minimum, hm, fun bound => ?_⟩
  obtain ⟨gap, depth, mesh, hmesh, fill⟩ := select bound
  refine ⟨gap, depth, mesh, hmesh, ?_⟩
  intro r pad hr A window time height source shift before after ι ρ I W J E physical raw
    target base e L R clip middle padded wrapper z lateral activeW activeE stationary active input output
    hHeight hOrder hSource hShift hKeep hPeriod hEnds hNest hWall hAvoid hW hWQ hPhy hPhyA hCharge
    hPhySep hE hPairs hMid hWrap hRaw hShell hGeometry
  have hPair := source.recodingSingleClip_slicePair hP hM shift time height before after
    hHeight hShift hKeep hPeriod hEnds
  obtain ⟨hDis, hZero, hL, hR, hSL, hSR, hNL, hNR, hCross⟩ := hPair
  have hLr : L.phaseGroup = r := hL.trans hSource
  have hRr : R.phaseGroup = r := hR.trans hSource
  obtain ⟨hAll, hTermRead, _, hPortRead⟩ := PeriodicMovieClip.pair_actualPhase_readback window L R hLr hRr
    (hSR.trans hSL.symm) (hNR.trans hNL.symm) hDis
  let S : Finset Bool := Finset.univ
  let phase := S.filter fun p => (clip p).axis = target ∧ (clip p).normalStart ≡ window.start [ZMOD (M : ℤ)]
  have hAll' : phase = S := hAll
  have hTerm : (phase.biUnion fun p => (clip p).movieCells) = L.movieCells ∪ R.movieCells := hTermRead
  have hAllDis : (S : Set Bool).PairwiseDisjoint fun p =>
      extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells := by
    intro b _ c _ hne
    cases b <;> cases c
    · exact (hne rfl).elim
    · exact hDis
    · exact hDis.symm
    · exact (hne rfl).elim
  have hPortZero : finiteRegionCharge P (S.biUnion fun p =>
      extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells) = 0 := by
    change finiteRegionCharge P (S.biUnion fun p => (clip p).movieCells) = 0
    rw [← hAll', hTerm]
    exact hZero
  have hRoom (p : Bool) (_ : p ∈ S) : (clip p).footprint.IsNestedIn A ∧ time ≤ (clip p).start ∧
      (clip p).start + ((clip p).width : ℤ) ≤ time + (height : ℤ) := by
    have hn : ((before + after : ℕ) : ℤ) ≤ (height : ℤ) := Int.ofNat_le.mpr hEnds
    push_cast at hn
    cases p
    · exact ⟨hNest false, le_rfl, by change time + (before : ℤ) ≤ time + (height : ℤ); omega⟩
    · exact ⟨hNest true, by change time ≤ time + (height : ℤ) - (after : ℤ); omega,
        by change time + (height : ℤ) - (after : ℤ) + (after : ℤ) ≤ time + (height : ℤ); omega⟩
  have hFit := window.terminal_fits time height S clip middle padded hRoom (fun p _ => hWall p)
    (fun p _ _ => (hAvoid p).1) (fun p _ _ => (hAvoid p).2)
  have hAxis (p : Bool) : (clip p).axis = target := by
    have h : (clip p).phaseGroup = r := by cases p; exact hLr; exact hRr
    exact ((clip p).phaseGroup_eq_iff r).mp h |>.1
  have hIn : input.finsetCells = reindexRegion e L.crossSection := by
    dsimp only [input]
    rw [HalfOpenLatticeBox.reindex_finsetCells]
    have h := (hAxis false).symm
    change target = L.axis at h
    rw [h]
    rfl
  have hOut : output.finsetCells = reindexRegion e R.crossSection := by
    dsimp only [output]
    rw [HalfOpenLatticeBox.reindex_finsetCells]
    have h := (hAxis true).symm
    change target = R.axis at h
    rw [h]
    rfl
  have hTarget : target = source.axis := by
    have h := (source.phaseGroup_eq_iff r).mp hSource
    exact h.1.symm
  have hQeq : Q = ContinuousRectangleTilings.reindexPalette e (ContinuousRectangleTilings.deleteAxisPalette P target) := by
    dsimp only [Q, e, target, phaseTargetBlockPalette]
    rw [hr]
  have main := hP.tile_actualPhase_of_projectedSlices_four M hM movie r.1 A time height hHeight
    window.start window.n window.startInside window.finishInside hOrder I W J E physical raw S clip
    hW hWQ hPhy hPhyA hCharge hPhySep hE hPairs hMid hAllDis hPortZero hFit hWrap hRaw hShell
  refine ?_
  have hFull := main (fun k hk _ => by
    obtain ⟨G⟩ := hGeometry k hk
    have hPairQ (ha : active k) :
        finiteRegionCharge Q input.finsetCells + finiteRegionCharge Q output.finsetCells = 0 := by
      have hLen : 0 < source.normalLength := by
        rcases ha with ⟨hl, hu⟩
        by_contra! he
        have hz : source.normalLength = 0 := by omega
        rw [hz, Nat.cast_zero, add_zero] at hu
        omega
      have hS := (hCross hLen).2
      rw [hIn, hOut, hQeq, hTarget, ← reindexChargeMap_finiteRegion, ← reindexChargeMap_finiteRegion,
        ← map_add, hS, map_zero]
    have hTile := fill G.chart 0 time height input output G.start G.finish (active k)
      hHeight G.full hPairQ G.terminalSep G.terminal
    let U := base.finsetCells \ stationary k
    let V := (phase.filter fun p => (clip p).normalStart ≤ z k ∧
      z k < (clip p).normalStart + ((clip p).normalLength : ℤ)).biUnion fun p => (clip p).crossSection
    have hPorts : reindexRegion e V = if active k then input.finsetCells ∪ output.finsetCells else ∅ := by
      have hRead := hPortRead (z k)
      change V = _ at hRead
      rw [hRead]
      by_cases hAct : active k
      · have ha : L.normalStart ≤ z k ∧ z k < L.normalStart + (L.normalLength : ℤ) := by
          simpa only [hSL, hNL] using hAct
        rw [if_pos ha, if_pos hAct, reindexRegion_union, hIn, hOut]
      · have ha : ¬ (L.normalStart ≤ z k ∧ z k < L.normalStart + (L.normalLength : ℤ)) := by
          simpa only [hSL, hNL] using hAct
        rw [if_neg ha, if_neg hAct]
        simp [reindexRegion]
    change FiniteRegionTiling Q (reindexRegion e U \ _) at hTile
    have hTile' : FiniteRegionTiling Q (reindexRegion e U \ reindexRegion e V) := by
      by_cases ha : active k
      · rw [hPorts, if_pos ha]
        simpa only [if_pos ha] using hTile
      · rw [hPorts, if_neg ha]
        simpa only [if_neg ha] using hTile
    rw [← reindexRegion_sdiff, hQeq] at hTile'
    have back := hTile'.reindex e.symm
    have hBack : FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P target) (U \ V) := by simpa only [reindexPalette_symm_reindex, reindexRegion_symm_reindex] using back
    have hForm : U \ V = base.finsetCells \ (stationary k ∪ V) := by
      ext u
      simp only [U, Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [hForm] at hBack
    exact hBack)
  change FiniteRegionTiling P (extrudedRegion movie time height (A.finsetCells \ (physical ∪ raw)) \
    (phase.biUnion fun p => (clip p).movieCells)) at hFull
  rwa [hTerm] at hFull

end ContinuousRectangleTilings
