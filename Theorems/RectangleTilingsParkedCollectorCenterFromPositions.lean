import Theorems.RectangleTilingsUniformParkedCollectorCenterBudget

/-! A real central collector from the original globally parked left/right
keys. Machine outputs may be included in either original sum of keys.
Only literal source/physical positions and their true charge are supplied;
all per-axis numerical data and all phase fillings are derived internally. -/

set_option autoImplicit false
set_option maxHeartbeats 20000000
noncomputable section
namespace ContinuousRectangleTilings
open StraightMovieBridge
open scoped BigOperators Classical

structure ParkedCollectorCenterPositions {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {cutoff minimum capMinimum a oldBound pad physicalBound rawBound physicalCount sourceCount : ℕ}
    {kb oldFat oldClear : Fin 3 → ℕ}
    (B : ParkedCollectorCenterBudget P M movie cutoff minimum capMinimum a oldBound pad physicalBound rawBound
      physicalCount sourceCount kb oldFat oldClear)
    {ι κ υ : Type} [Fintype υ] {start finish : ℤ} (C : LiteralMovieChronology start finish M)
    (A : HalfOpenLatticeBox 3) (physical : Finset (Site 3))
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) (boxes : υ → HalfOpenLatticeBox 3) : Prop where
  hCount : C.count = 3 * (M : ℕ)
  hAmbient : ∀ j, (B.numerics.ambientMinimum : ℤ) ≤ A.upper j - A.lower j
  hClock : ∀ k < C.count, B.numerics.movieMinimum ≤ (C.cell k).width
  hLeft : ∀ p ∈ J, (X p).arrival = (C.cell (actualCollectorReceive X p)).lower ∧
    (X p).arrivalWidth ≤ (C.cell (actualCollectorReceive X p)).width
  hRight : ∀ p ∈ K, (Y p).cut = (C.cell (actualCollectorEmit Y p)).upper ∧
    (Y p).outgoing.width ≤ (C.cell (actualCollectorEmit Y p)).width
  hLeftWidth : ∀ p ∈ J, minimum ≤ (X p).arrivalWidth ∧ (X p).arrivalWidth ≤ oldBound
  hRightWidth : ∀ p ∈ K, minimum ≤ (Y p).outgoing.width ∧ (Y p).outgoing.width ≤ oldBound
  hPhysicalCount : Fintype.card υ ≤ physicalCount
  hSources : J.card + K.card ≤ sourceCount
  hBoxNest : ∀ i, (boxes i).IsNestedIn A
  hBoxSize : ∀ i j, (B.spineMinimum : ℤ) ≤ (boxes i).upper j - (boxes i).lower j ∧
    (boxes i).upper j - (boxes i).lower j ≤ (physicalBound : ℤ)
  hBoxWall : ∀ i j,
    ((boxes i).lower j = A.lower j ∨ (B.numerics.sourceGuard : ℤ) ≤ (boxes i).lower j - A.lower j) ∧
    ((boxes i).upper j = A.upper j ∨ (B.numerics.sourceGuard : ℤ) ≤ A.upper j - (boxes i).upper j)
  hBoxPair : Pairwise fun i j => (boxes i).SeparatedBy (boxes j) (B.numerics.sourceGuard : ℤ)
  hNest : ∀ p ∈ J.disjSum K, (continuingLaneClip X Y p).footprint.IsNestedIn A
  hNormalPositive : ∀ p ∈ J.disjSum K,
    (continuingLaneClip X Y p).footprint.lower (continuingLaneClip X Y p).normal <
    (continuingLaneClip X Y p).footprint.upper (continuingLaneClip X Y p).normal
  hShort : ∀ p ∈ J.disjSum K, ∀ j ≠ (continuingLaneClip X Y p).normal,
    ((max cutoff minimum : ℕ) : ℤ) ≤ (continuingLaneClip X Y p).footprint.upper j -
    (continuingLaneClip X Y p).footprint.lower j ∧
    (continuingLaneClip X Y p).footprint.upper j - (continuingLaneClip X Y p).footprint.lower j ≤
    ((min rawBound oldBound : ℕ) : ℤ)
  hShortWall : ∀ p ∈ J.disjSum K, ∀ j ≠ (continuingLaneClip X Y p).normal,
    (B.numerics.sourceGuard : ℤ) ≤ (continuingLaneClip X Y p).footprint.lower j - A.lower j ∧
    (B.numerics.sourceGuard : ℤ) ≤ A.upper j - (continuingLaneClip X Y p).footprint.upper j
  hOwnWall : ∀ p ∈ J.disjSum K,
    ((continuingLaneClip X Y p).footprint.lower (continuingLaneClip X Y p).normal = A.lower (continuingLaneClip X Y p).normal ∨
    ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤
    (continuingLaneClip X Y p).footprint.lower (continuingLaneClip X Y p).normal - A.lower (continuingLaneClip X Y p).normal) ∧
    ((continuingLaneClip X Y p).footprint.upper (continuingLaneClip X Y p).normal = A.upper (continuingLaneClip X Y p).normal ∨
    ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤
    A.upper (continuingLaneClip X Y p).normal - (continuingLaneClip X Y p).footprint.upper (continuingLaneClip X Y p).normal)
  hFar : ∀ p ∈ J.disjSum K,
    (B.numerics.sourceGuard : ℤ) ≤ (continuingLaneClip X Y p).footprint.lower (continuingLaneClip X Y p).normal - A.lower (continuingLaneClip X Y p).normal ∨
    (B.numerics.sourceGuard : ℤ) ≤ A.upper (continuingLaneClip X Y p).normal - (continuingLaneClip X Y p).footprint.upper (continuingLaneClip X Y p).normal
  hPair : (J.disjSum K : Set (ι ⊕ κ)).Pairwise fun p q =>
    (continuingLaneClip X Y p).footprint.SeparatedBy (continuingLaneClip X Y q).footprint (B.numerics.sourceGuard : ℤ)
  hSourceBox : ∀ p ∈ J.disjSum K, ∀ i,
    (continuingLaneClip X Y p).footprint.SeparatedBy (boxes i) (B.numerics.sourceGuard : ℤ)
  hPhysicalSub : physical ⊆ Finset.univ.biUnion (fun i => (boxes i).finsetCells)
  hPatch : FiniteRegionTiling (deleteAxisPalette P movie)
    ((Finset.univ.biUnion fun i => (boxes i).finsetCells) \ physical)

theorem ParkedCollectorCenterBudget.tile_center
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) {M : ℕ+} {movie : Fin 4}
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {cutoff minimum capMinimum a oldBound pad physicalBound rawBound physicalCount sourceCount : ℕ}
    {kb oldFat oldClear : Fin 3 → ℕ}
    (B : ParkedCollectorCenterBudget P M movie cutoff minimum capMinimum a oldBound pad physicalBound rawBound
      physicalCount sourceCount kb oldFat oldClear)
    {ι κ υ : Type} [Fintype υ] {start finish : ℤ} (C : LiteralMovieChronology start finish M)
    (A : HalfOpenLatticeBox 3) (physical : Finset (Site 3))
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) (boxes : υ → HalfOpenLatticeBox 3)
    (G : ParkedCollectorCenterPositions B C A physical J X K Y boxes)
    (hAmbient : finiteRegionCharge (deleteAxisPalette P movie) (A.finsetCells \ physical) = 0)
    (hCuts : ∀ p ∈ J, (X p).cut ≤ start)
    (hArrivals : ∀ p ∈ K, finish ≤ (Y p).arrival)
    (sourceL : ι → Finset (Site 4)) (sourceR : κ → Finset (Site 4))
    (hSource : (∑ p ∈ J, finiteRegionCharge P (sourceL p)) +
      (∑ p ∈ K, finiteRegionCharge P (sourceR p)) = 0)
    (hL : ∀ p ∈ J, finiteRegionCharge P (sourceL p) + finiteRegionCharge P (X p).incoming.movieCells = 0)
    (hR : ∀ p ∈ K, finiteRegionCharge P (sourceR p) + finiteRegionCharge P (Y p).outgoing.movieCells = 0) :
    let bridges := (J.biUnion fun p => (X p).cells) ∪ (K.biUnion fun p => (Y p).cells)
    let reserve := bridges.filter (fun u => start ≤ u movie ∧ u movie < finish)
    reserve ⊆ extrudedRegion movie start C.height (A.finsetCells \ physical) ∧
      FiniteRegionTiling P (extrudedRegion movie start C.height (A.finsetCells \ physical) \ reserve) := by
  intro bridges reserve
  have hGuard : (0 : ℤ) ≤ B.numerics.sourceGuard := Int.natCast_nonneg _
  have hJ (p : ι) (hp : p ∈ J) : (X p).outgoing.footprint.finsetCells ⊆ A.finsetCells \ physical := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨(G.hNest (.inl p) (Finset.inl_mem_disjSum.mpr hp)).finsetCells_subset hu, ?_⟩
    intro hPhys
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (G.hPhysicalSub hPhys)
    exact Finset.disjoint_left.mp ((G.hSourceBox (.inl p) (Finset.inl_mem_disjSum.mpr hp) i).disjoint_finsetCells hGuard) hu hi
  have hK (p : κ) (hp : p ∈ K) : (Y p).outgoing.footprint.finsetCells ⊆ A.finsetCells \ physical := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨(G.hNest (.inr p) (Finset.inr_mem_disjSum.mpr hp)).finsetCells_subset hu, ?_⟩
    intro hPhys
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (G.hPhysicalSub hPhys)
    exact Finset.disjoint_left.mp ((G.hSourceBox (.inr p) (Finset.inr_mem_disjSum.mpr hp) i).disjoint_finsetCells hGuard) hu hi
  have hSepJ : (J : Set ι).PairwiseDisjoint fun p => (X p).outgoing.footprint.finsetCells := by
    intro p hp q hq hne
    exact (G.hPair (Finset.inl_mem_disjSum.mpr hp) (Finset.inl_mem_disjSum.mpr hq)
      (fun h => hne (Sum.inl.inj h))).disjoint_finsetCells hGuard
  have hSepK : (K : Set κ).PairwiseDisjoint fun p => (Y p).outgoing.footprint.finsetCells := by
    intro p hp q hq hne
    exact (G.hPair (Finset.inr_mem_disjSum.mpr hp) (Finset.inr_mem_disjSum.mpr hq)
      (fun h => hne (Sum.inr.inj h))).disjoint_finsetCells hGuard
  have hCross (p : ι) (hp : p ∈ J) (q : κ) (hq : q ∈ K) :
      Disjoint (X p).outgoing.footprint.finsetCells (Y q).outgoing.footprint.finsetCells :=
    (G.hPair (Finset.inl_mem_disjSum.mpr hp) (Finset.inr_mem_disjSum.mpr hq) (by simp)).disjoint_finsetCells hGuard
  have hTerminal := twoEndedTerminal_pairwise J X K Y hSepJ hSepK hCross
  have hZero := twoEndedTerminal_charge_zero_of_source_sum J X K Y sourceL sourceR hTerminal hSource hL hR
  have hCell (axis : Fin 3) : 0 < (B.budget axis).C := by have h := (B.budget axis).coarse; omega
  have hSeeds (r : CollectorPhaseGroup M) := B.numerics.exists_seed_of_positions B.cutoff_period B.cap_pad hCell
    C G.hCount A physical J X K Y boxes minimum G.hAmbient G.hClock G.hLeft G.hRight G.hLeftWidth G.hRightWidth
    G.hPhysicalCount G.hSources G.hBoxNest G.hBoxSize G.hBoxWall G.hBoxPair G.hNest G.hNormalPositive
    G.hShort G.hShortWall G.hOwnWall G.hFar G.hPair G.hSourceBox G.hPhysicalSub G.hPatch r
  let seed (r : CollectorPhaseGroup M) := Classical.choice (hSeeds r)
  have hFrame (axis : Fin 3) : oldBound + 2 * oldClear axis ≤ oldBound + 2 * Finset.univ.sup oldClear :=
    Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Finset.le_sup (Finset.mem_univ axis))) oldBound
  apply tile_twoEndedCollector_of_phaseSlots hP hM C G.hCount A.finsetCells physical J X K Y hTerminal hZero
    hAmbient hJ hK hSepJ hSepK hCross
    (fun p hp => ⟨hCuts p hp, (G.hLeft p hp).1, (G.hLeft p hp).2⟩)
    (fun p hp => ⟨(G.hRight p hp).1, hArrivals p hp, (G.hRight p hp).2⟩)
  intro r _ _ _ _ _
  exact B.compiler M hM B.cutoff_period movie A physical J X K Y r
    (C.cell (collectorPhaseIndex M r).val).lower (C.cell (collectorPhaseIndex M r).val).width
    minimum (middleCollectorNativeCount physicalCount) (2 * sourceCount) oldBound (oldClear r.1)
    (B.budget r.1).C (B.budget r.1).mesh (oldBound + 2 * Finset.univ.sup oldClear)
    (seed r) (hFrame r.1) (B.target r.1) hAmbient hTerminal hZero

end ContinuousRectangleTilings
