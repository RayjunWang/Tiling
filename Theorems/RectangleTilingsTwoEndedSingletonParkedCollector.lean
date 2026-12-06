import Theorems.RectangleTilingsSingletonParkedPhaseSolver
import Theorems.RectangleTilingsBackwardUnaryParkingCharge
import Theorems.RectangleTilingsSelectedLiteralPhaseWindow

/-! The two-ended parked collector is solved using its actual singleton
terminal geometry. The source charge ledger is retained through both
orientations. Numerical solvers are selected here; there is no supplied
positive target-phase filler. The sole remaining filling input for each
geometric plan is its literal projected native cap-and-middle complement.
-/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

namespace ContinuousRectangleTilings
open scoped BigOperators Classical
open StraightMovieBridge

structure SingletonParkedCollectorPhase {τ : Type} (P : Finset (Box 4)) (M : ℕ+)
    (movie : Fin 4) (A : HalfOpenLatticeBox 3) (physical raw : Finset (Site 3))
    (S : Finset τ) (clip : τ → PeriodicMovieClip M movie) (upper : τ → Bool)
    (time : ℤ) (height : ℕ) (r : CollectorPhaseGroup M)
    (minimum nativeCount carrierCount oldBound oldClear C mesh : ℕ) where
  nativeKey : Type
  foreignKey : Type
  pad : ℕ
  window : SelectedLiteralPhaseWindow A r pad
  I : Finset nativeKey
  W : nativeKey → HalfOpenLatticeBox 3
  J : Finset foreignKey
  E : foreignKey → HalfOpenLatticeBox 3
  geometry : SingletonParkedPhasePlan P M movie r.1 A time height window.start window.n
    I W J E physical raw S clip upper minimum nativeCount carrierCount oldBound oldClear C mesh

namespace SingletonParkedCollectorPhase

variable {τ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
  {physical raw : Finset (Site 3)} {S : Finset τ} {clip : τ → PeriodicMovieClip M movie} {upper : τ → Bool}
  {time : ℤ} {height : ℕ} {r : CollectorPhaseGroup M}
  {minimum nativeCount carrierCount oldBound oldClear C mesh : ℕ}
  (D : SingletonParkedCollectorPhase P M movie A physical raw S clip upper time height r
    minimum nativeCount carrierCount oldBound oldClear C mesh)

def nativeComplement : Finset (Site 3) :=
  (((phaseCapCells A r.1 D.window.start D.window.finish ∪ D.I.biUnion (fun p => (D.W p).finsetCells)) \
    physical) \ D.J.biUnion (fun p => (D.E p).finsetCells))

theorem tile {frameBound : ℕ} (hFrame : oldBound + 2 * oldClear ≤ frameBound)
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hHeight : (M : ℕ) ∣ height)
    (hClips : (S : Set τ).PairwiseDisjoint fun p => (clip p).movieCells)
    (hCharge : finiteRegionCharge P (S.biUnion fun p => (clip p).movieCells) = 0)
    (solve : ∀ B : HalfOpenLatticeBox 3, ∀ stationary ports : Finset (Site 3),
      BoundaryGroupedBlockData minimum nativeCount carrierCount 1 oldBound oldClear C mesh frameBound B stationary ports →
      finiteRegionCharge (phaseTargetBlockPalette P movie r.1) (B.finsetCells \ (stationary ∪ ports)) = 0 →
      FiniteRegionTiling (phaseTargetBlockPalette P movie r.1) (B.finsetCells \ (stationary ∪ ports)))
    (hWrap : FiniteRegionTiling (deleteAxisPalette P movie) D.nativeComplement) :
    FiniteRegionTiling P (extrudedRegion movie time height (A.finsetCells \ (physical ∪ raw)) \
      (S.filter (fun p => (clip p).phaseGroup = r)).biUnion (fun p => (clip p).movieCells)) := by
  have solveSmall (B : HalfOpenLatticeBox 3) (stationary ports : Finset (Site 3))
      (G : BoundaryGroupedBlockData minimum nativeCount carrierCount 1 oldBound oldClear C mesh
        (oldBound + 2 * oldClear) B stationary ports)
      (hQ : finiteRegionCharge (phaseTargetBlockPalette P movie r.1) (B.finsetCells \ (stationary ∪ ports)) = 0) :
      FiniteRegionTiling (phaseTargetBlockPalette P movie r.1) (B.finsetCells \ (stationary ∪ ports)) := by
    let G' : BoundaryGroupedBlockData minimum nativeCount carrierCount 1 oldBound oldClear C mesh frameBound
        B stationary ports := { G with frame_width := fun p j => (G.frame_width p j).trans (Int.ofNat_le.mpr hFrame) }
    exact solve B stationary ports G' hQ
  have h := D.geometry.tile hP hM hHeight hClips hCharge solveSmall hWrap
  rw [D.window.terminalFilter_eq S clip] at h
  exact h

end SingletonParkedCollectorPhase

namespace StraightMovieBridge

theorem twoEndedTerminal_pairwise {ι κ : Type} {M : ℕ+} {movie : Fin 4}
    (J : Finset ι) (X : ι → StraightMovieBridge M movie) (K : Finset κ) (Y : κ → StraightMovieBridge M movie)
    (hJ : (J : Set ι).PairwiseDisjoint fun p => (X p).outgoing.footprint.finsetCells)
    (hK : (K : Set κ).PairwiseDisjoint fun p => (Y p).outgoing.footprint.finsetCells)
    (hCross : ∀ p ∈ J, ∀ q ∈ K, Disjoint (X p).outgoing.footprint.finsetCells (Y q).outgoing.footprint.finsetCells) :
    (J.disjSum K : Set (ι ⊕ κ)).PairwiseDisjoint
      (fun p => ((Sum.elim (fun p => (X p).incoming) (fun q => (Y q).outgoing)) p).movieCells) := by
  have hFrom (U V : PeriodicMovieClip M movie)
      (h : Disjoint U.footprint.finsetCells V.footprint.finsetCells) : Disjoint U.movieCells V.movieCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp h ((mem_extrudedRegion _ _ _ _ u).mp hu).2.2
      ((mem_extrudedRegion _ _ _ _ u).mp hv).2.2
  intro p hp q hq hpq
  cases p with
  | inl p =>
    have hp' := Finset.inl_mem_disjSum.mp hp
    cases q with
    | inl q => exact hFrom _ _ (hJ hp' (Finset.inl_mem_disjSum.mp hq) (fun h => hpq (congrArg Sum.inl h)))
    | inr q => exact hFrom _ _ (hCross p hp' q (Finset.inr_mem_disjSum.mp hq))
  | inr p =>
    have hp' := Finset.inr_mem_disjSum.mp hp
    cases q with
    | inl q => exact hFrom _ _ (hCross q (Finset.inl_mem_disjSum.mp hq) p hp').symm
    | inr q => exact hFrom _ _ (hK hp' (Finset.inr_mem_disjSum.mp hq) (fun h => hpq (congrArg Sum.inr h)))

theorem twoEndedTerminal_charge_zero_of_source_sum {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (J : Finset ι) (X : ι → StraightMovieBridge M movie) (K : Finset κ) (Y : κ → StraightMovieBridge M movie)
    (sourceL : ι → Finset (Site 4)) (sourceR : κ → Finset (Site 4))
    (hDis : (J.disjSum K : Set (ι ⊕ κ)).PairwiseDisjoint
      (fun p => ((Sum.elim (fun p => (X p).incoming) (fun q => (Y q).outgoing)) p).movieCells))
    (hSource : (∑ p ∈ J, finiteRegionCharge P (sourceL p)) + (∑ p ∈ K, finiteRegionCharge P (sourceR p)) = 0)
    (hL : ∀ p ∈ J, finiteRegionCharge P (sourceL p) + finiteRegionCharge P (X p).incoming.movieCells = 0)
    (hR : ∀ p ∈ K, finiteRegionCharge P (sourceR p) + finiteRegionCharge P (Y p).outgoing.movieCells = 0) :
    finiteRegionCharge P ((J.disjSum K).biUnion
      (fun p => ((Sum.elim (fun p => (X p).incoming) (fun q => (Y q).outgoing)) p).movieCells)) = 0 := by
  have hSumL : (∑ p ∈ J, finiteRegionCharge P (sourceL p)) +
      (∑ p ∈ J, finiteRegionCharge P (X p).incoming.movieCells) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero hL
  have hSumR : (∑ p ∈ K, finiteRegionCharge P (sourceR p)) +
      (∑ p ∈ K, finiteRegionCharge P (Y p).outgoing.movieCells) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero hR
  unfold finiteRegionCharge
  rw [Finset.sum_biUnion hDis, Finset.sum_disjSum]
  change (∑ p ∈ J, finiteRegionCharge P (X p).incoming.movieCells) +
    (∑ p ∈ K, finiteRegionCharge P (Y p).outgoing.movieCells) = 0
  linear_combination (norm := abel) hSumL + hSumR - hSource

end StraightMovieBridge

theorem TwoAxisCondition.exists_uniformTwoEndedSingletonParkedCollector_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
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
    let all := J.disjSum H
    let terminal := Sum.elim (fun p => (X p).incoming) (fun q => (Y q).outgoing)
    let receive := fun p => (collectorPhaseIndex M (X p).incoming.phaseGroup).val
    let emit := fun q => (collectorPhaseIndex M (Y q).outgoing.phaseGroup).val
    let upper : ι ⊕ κ → Bool := Sum.elim (fun _ => false) (fun _ => true)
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
    ∀ (data : ∀ r : CollectorPhaseGroup M,
      SingletonParkedCollectorPhase P M movie A physical
        (continuingCollectorLanes J X receive H Y emit (collectorPhaseIndex M r).val)
        all terminal upper (C.cell (collectorPhaseIndex M r).val).lower (C.cell (collectorPhaseIndex M r).val).width r
        minimum nativeCount carrierCount oldBound (oldClear r.1) (budget r.1).C (budget r.1).mesh),
    (∀ r, FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) (data r).nativeComplement) →
    let bridges := (J.biUnion fun p => (X p).cells) ∪ (H.biUnion fun q => (Y q).cells)
    let reserve := bridges.filter (fun u => start ≤ u movie ∧ u movie < finish)
    reserve ⊆ extrudedRegion movie start C.height (A.finsetCells \ physical) ∧
      FiniteRegionTiling P (extrudedRegion movie start C.height (A.finsetCells \ physical) \ reserve) := by
  obtain ⟨D, hD, select⟩ := hP.exists_groupedTargetBlockFamily_four movie
  refine ⟨D, hD, ?_⟩
  intro M hM hDM
  obtain ⟨minimum, hMinimum, select⟩ := select M hM hDM
  refine ⟨minimum, hMinimum, ?_⟩
  intro a ha haM oldBound
  obtain ⟨K, oldFat, oldClear, hEarly, select⟩ := select a ha haM 1 oldBound
  refine ⟨K, oldFat, oldClear, hEarly, ?_⟩
  intro nativeCount carrierCount
  obtain ⟨fat, clear, hLate, budget, solve⟩ := select nativeCount carrierCount
    (oldBound + 2 * (Finset.univ.sup oldClear))
  refine ⟨fat, clear, hLate, budget, ?_⟩
  intro ι κ start finish C hCount A physical J X H Y sourceL sourceR all terminal receive emit upper
    hAmbient hJ hH hSepJ hSepH hCross hTimeL hTimeR hSource hL hR data hWrap bridges reserve
  have hTerminal := StraightMovieBridge.twoEndedTerminal_pairwise J X H Y hSepJ hSepH hCross
  have hZero := StraightMovieBridge.twoEndedTerminal_charge_zero_of_source_sum
    J X H Y sourceL sourceR hTerminal hSource hL hR
  have hFrame (axis : Fin 3) : oldBound + 2 * oldClear axis ≤ oldBound + 2 * (Finset.univ.sup oldClear) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Finset.le_sup (Finset.mem_univ axis))) oldBound
  exact StraightMovieBridge.tile_twoEndedCollector_of_phaseSlots hP hM C hCount A.finsetCells physical
    J X H Y hTerminal hZero hAmbient hJ hH hSepJ hSepH hCross hTimeL hTimeR (fun r _ _ => by
      have hk : (collectorPhaseIndex M r).val < C.count := hCount.symm ▸ (collectorPhaseIndex M r).isLt
      exact (data r).tile (hFrame r.1) hP hM (C.cell_width_dvd hk) hTerminal hZero
        (solve r.1) (hWrap r))

end ContinuousRectangleTilings
