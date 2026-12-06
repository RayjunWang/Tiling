import Theorems.RectangleTilingsSingleMovePhase

/-! One early period and minimum work for all three possible normals
of a single moved channel. -/

set_option autoImplicit false
set_option maxHeartbeats 9600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

def SingleMoveBlockGeometry.weakenMinimum
    {minimum lower bound gap depth mesh : ℕ} {time : ℤ} {height : ℕ}
    {region : Finset (Site 3)} {input output : HalfOpenLatticeBox 3} {active : Prop}
    (G : SingleMoveBlockGeometry minimum bound gap depth mesh time height region input output active)
    (h : lower ≤ minimum) : SingleMoveBlockGeometry lower bound gap depth mesh time height region input output active := by
  refine { G with terminal := ?_ }
  intro b hActive
  obtain ⟨hNest, hThick, hTime, hMargin⟩ := G.terminal b hActive
  exact ⟨hNest, fun j => ⟨(Int.ofNat_le.mpr h).trans (hThick j).1, (hThick j).2⟩, hTime, hMargin⟩

theorem TwoAxisCondition.exists_uniformSingleMovePhase_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
    ∀ bound : ℕ, ∃ gap depth mesh : Fin 3 → ℕ, (∀ i, 0 < mesh i) ∧
    ∀ {r : CollectorPhaseGroup M} {pad : ℕ}
      (A : HalfOpenLatticeBox 3) (window : SelectedLiteralPhaseWindow A r pad)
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
    (∀ k < window.n, Nonempty (SingleMoveBlockGeometry minimum bound (gap r.1) (depth r.1) (mesh r.1) time height
      (reindexRegion e (base.finsetCells \ stationary k)) input output (active k))) →
    FiniteRegionTiling P (extrudedRegion movie time height (A.finsetCells \ (physical ∪ raw)) \ (L.movieCells ∪ R.movieCells)) := by
  classical
  choose threshold hThreshold build using fun axis => hP.exists_singleMovePhase_four movie axis
  let axes := (Finset.univ : Finset (Fin 3))
  let D := axes.sup threshold
  have hD (i : Fin 3) : threshold i ≤ D := Finset.le_sup (Finset.mem_univ i)
  refine ⟨D, (hThreshold 0).trans_le (hD 0), ?_⟩
  intro M hM hBig
  choose min hMin build using fun axis => build axis M hM ((hD axis).trans hBig)
  let minimum := axes.sup min
  have hMinimum (i : Fin 3) : min i ≤ minimum := Finset.le_sup (Finset.mem_univ i)
  refine ⟨minimum, (hMin 0).trans_le (hMinimum 0), fun bound => ?_⟩
  choose gap depth mesh hMesh solve using fun axis => build axis bound
  refine ⟨gap, depth, mesh, hMesh, ?_⟩
  intro r pad A window time height source shift before after ι ρ I W J E physical raw
    target base e L R clip middle padded wrapper z lateral activeW activeE stationary active input output
    hHeight hOrder hSource hShift hKeep hPeriod hEnds hNest hWall hAvoid hW hWQ hPhy hPhyA hCharge
    hPhySep hE hPairs hMid hWrap hRaw hShell hGeometry
  exact solve r.1 rfl A window time height source shift before after I W J E physical raw
    hHeight hOrder hSource hShift hKeep hPeriod hEnds hNest hWall hAvoid hW hWQ hPhy hPhyA hCharge
    hPhySep hE hPairs hMid hWrap hRaw hShell
    (fun k hk => by
      obtain ⟨G⟩ := hGeometry k hk
      exact ⟨G.weakenMinimum (hMinimum r.1)⟩)

end ContinuousRectangleTilings
