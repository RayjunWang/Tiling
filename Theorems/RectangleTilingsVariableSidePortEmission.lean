import Theorems.RectangleTilingsSidePortPlacement
import Theorems.RectangleTilingsParticleStageChain
import Theorems.RectangleTilingsMultiDenseContextMovies

/-!
# Simultaneous side-port emission with independent heights

The local lower fill, physical hole, and outgoing tail in each protected
carrier use that port's own vertical cut. Horizontal disjointness keeps
these partitions independent throughout the common stage.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ParticleBoundaryStages TypedParticle SparseDetours

private theorem variableSidePort_union_partition {α ι : Type} [DecidableEq α]
    (full passive outside : Finset α) (ports : Finset ι)
    (carrier lower hole tail : ι → Finset α)
    (hc : (ports : Set ι).PairwiseDisjoint carrier)
    (hPassive : ∀ p ∈ ports, Disjoint passive (carrier p))
    (hSub : ∀ p ∈ ports, carrier p ⊆ full)
    (hOutside : outside = full \ (passive ∪ ports.biUnion carrier))
    (hLocal : ∀ p ∈ ports, Disjoint (lower p) (hole p) ∧
      Disjoint (lower p ∪ hole p) (tail p) ∧ ((lower p ∪ hole p) ∪ tail p = carrier p)) :
    full \ ((ports.biUnion hole) ∪ (passive ∪ ports.biUnion tail)) =
      outside ∪ ports.biUnion lower := by
  classical
  have hLower (p : ι) (hp : p ∈ ports) : lower p ⊆ carrier p := by
    rw [← (hLocal p hp).2.2]
    exact (Finset.subset_union_left).trans Finset.subset_union_left
  have hHole (p : ι) (hp : p ∈ ports) : hole p ⊆ carrier p := by
    rw [← (hLocal p hp).2.2]
    exact (Finset.subset_union_right).trans Finset.subset_union_left
  have hTail (p : ι) (hp : p ∈ ports) : tail p ⊆ carrier p := by
    rw [← (hLocal p hp).2.2]
    exact Finset.subset_union_right
  ext u
  constructor
  · intro hu
    obtain ⟨hFull, hRes⟩ := Finset.mem_sdiff.mp hu
    have hNPass : u ∉ passive := fun hp => hRes (Finset.mem_union_right _ (Finset.mem_union_left _ hp))
    by_cases hCar : u ∈ ports.biUnion carrier
    · obtain ⟨p, hp, hCar⟩ := Finset.mem_biUnion.mp hCar
      rw [← (hLocal p hp).2.2] at hCar
      rcases Finset.mem_union.mp hCar with hLH | ht
      · rcases Finset.mem_union.mp hLH with hl | hh
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hl⟩)
        · exact (hRes (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, hp, hh⟩))).elim
      · exact (hRes (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, ht⟩)))).elim
    · apply Finset.mem_union_left
      rw [hOutside]
      exact Finset.mem_sdiff.mpr ⟨hFull, fun h => (Finset.mem_union.mp h).elim hNPass hCar⟩
  · intro hu
    rcases Finset.mem_union.mp hu with hOut | hl
    · rw [hOutside] at hOut
      obtain ⟨hFull, hExclude⟩ := Finset.mem_sdiff.mp hOut
      refine Finset.mem_sdiff.mpr ⟨hFull, ?_⟩
      intro h
      rcases Finset.mem_union.mp h with hh | hpt
      · obtain ⟨p, hp, hh⟩ := Finset.mem_biUnion.mp hh
        exact hExclude (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hHole p hp hh⟩))
      · rcases Finset.mem_union.mp hpt with hp | ht
        · exact hExclude (Finset.mem_union_left _ hp)
        · obtain ⟨p, hp, ht⟩ := Finset.mem_biUnion.mp ht
          exact hExclude (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hTail p hp ht⟩))
    · obtain ⟨p, hp, hl⟩ := Finset.mem_biUnion.mp hl
      have hpc := hLower p hp hl
      have hUnique (q : ι) (hq : q ∈ ports) (hqc : u ∈ carrier q) : p = q := by
        by_contra hne
        exact Finset.disjoint_left.mp (hc hp hq hne) hpc hqc
      refine Finset.mem_sdiff.mpr ⟨hSub p hp hpc, ?_⟩
      intro h
      rcases Finset.mem_union.mp h with hh | hpt
      · obtain ⟨q, hq, hh⟩ := Finset.mem_biUnion.mp hh
        obtain rfl := hUnique q hq (hHole q hq hh)
        exact Finset.disjoint_left.mp (hLocal p hp).1 hl hh
      · rcases Finset.mem_union.mp hpt with hb | ht
        · exact Finset.disjoint_left.mp (hPassive p hp) hb hpc
        · obtain ⟨q, hq, ht⟩ := Finset.mem_biUnion.mp ht
          obtain rfl := hUnique q hq (hTail q hq ht)
          exact Finset.disjoint_left.mp (hLocal p hp).2.1 (Finset.mem_union_left _ hl) ht

set_option maxHeartbeats 1000000 in
/-- Absorb literal side ports at their independent fronts in one common
stage. Passive columns retain their anchors and heights. -/
theorem TwoAxisCondition.exists_variableSidePortBoundaryStage_with_packets_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (B : HalfOpenLatticeBox 2) (ports : Finset ι)
      (origin : ι → Site 2) (sizes : ι → Box 2) (lo hi : ι → Fin 2 → ℕ)
      (depth : ι → ℕ) (a : ℕ) (_ha : 0 < a) (passive : Boundary a)
      (start : ℤ) (front : ι → ℕ) (H : ℕ),
      let car := fun p => macroGridBox (origin p) a (sizes p)
      let F := fun p => (regularBoxEnclosure (car p) a (lo p) (hi p)).finsetCells
      let hole := fun p => tailPrismCells (start + (front p : ℤ)) (depth p) (F p)
      BottomPortClearance C B (ports.disjSum passive.anchors) (Sum.elim car (square a)) →
      (∀ p ∈ ports, ∀ i, lo p i ≤ regularBoxWidth (car p) i / a) →
      (∀ p ∈ ports, ∀ i, hi p i ≤ regularBoxWidth (car p) i / a) →
      (∀ p ∈ ports, ∃ i, ((M : ℕ) : ℤ) ∣ (car p).upper i - (car p).lower i) →
      (∀ p ∈ ports, front p + depth p ≤ H) →
      (∀ p ∈ ports, front p = 0 ∨ C ≤ front p) → C ≤ H → (M : ℕ) ∣ H →
      passive.Fits B.finsetCells H →
      Nat.ModEq (M : ℕ) a 1 → start ≡ 0 [ZMOD (M : ℕ)] →
      ∃ (active : Boundary a) (hCross : Disjoint passive.footprints active.footprints),
        let holes := ports.biUnion hole
        let output := passive.append active hCross
        active.footprints = ports.biUnion (fun p => (car p).finsetCells) ∧
        (∀ x ∈ active.anchors, ∃ p ∈ ports,
          (square a x).finsetCells ⊆ (car p).finsetCells ∧
          active.height x = if (square a x).finsetCells ⊆ F p then front p + depth p else front p) ∧
        (∀ x ∈ passive.anchors, x ∈ output.anchors ∧ output.height x = passive.height x) ∧
        PositiveBoundaryStage P B.finsetCells passive output holes start H ∧
        finiteRegionCharge P (active.prefix start) = finiteRegionCharge P holes ∧
        Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (output.inventory M)) =
          Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (passive.inventory M)) +
            finiteRegionCharge P holes ∧
        active.anchors = ports.biUnion (fun p =>
          (sidePortCarrierBoundary (origin p) a _ha (sizes p) (F p) (front p) (depth p)).anchors) ∧
        (∀ p ∈ ports, ∀ u ∈ (sidePortCarrierBoundary (origin p) a _ha (sizes p) (F p) (front p) (depth p)).anchors,
          active.height u = (sidePortCarrierBoundary (origin p) a _ha (sizes p) (F p) (front p) (depth p)).height u) := by
  classical
  obtain ⟨E, hE, hExt⟩ := hP.exists_periodicPuncturedBackground_three M (fun R hR => hM R hR 0)
  obtain ⟨L, hLoc⟩ := hP.exists_sidePortCarrierEmission_threshold_three M hM
  let C := max E L
  have hEL : E ≤ C := le_max_left _ _
  have hLL : L ≤ C := le_max_right _ _
  refine ⟨C, hE.trans_le hEL, ?_⟩
  intro ι B ports origin sizes lo hi depth a ha passive start front H
  dsimp only
  intro hG hlo hhi hPeriod hDepth hFront hHeight hDiv hPass hPhase hStart
  let car (p : ι) := macroGridBox (origin p) a (sizes p)
  let F (p : ι) := (regularBoxEnclosure (car p) a (lo p) (hi p)).finsetCells
  let packet (p : ι) := sidePortCarrierBoundary (origin p) a ha (sizes p) (F p) (front p) (depth p)
  let c3 (p : ι) := tailPrismCells start H (car p).finsetCells
  let lower (p : ι) := tailPrismCells start (front p) (car p).finsetCells
  let hole (p : ι) := tailPrismCells (start + (front p : ℤ)) (depth p) (F p)
  let tail (p : ι) := (packet p).tail start H
  let full := tailPrismCells start H B.finsetCells
  let parked := tailPrismCells start H passive.footprints
  let outside := tailPrismCells start H
    (B.finsetCells \ (ports.biUnion (fun p => (car p).finsetCells) ∪ passive.footprints))
  have htagL {p : ι} (hp : p ∈ ports) : Sum.inl p ∈ ports.disjSum passive.anchors :=
    Finset.inl_mem_disjSum.mpr hp
  have htagR {x : Site 2} (hx : x ∈ passive.anchors) : Sum.inr x ∈ ports.disjSum passive.anchors :=
    Finset.inr_mem_disjSum.mpr hx
  let boxes : ι ⊕ Site 2 → HalfOpenLatticeBox 2 := Sum.elim car (square a)
  have tagDisjoint (p q : ι ⊕ Site 2) (hp : p ∈ ports.disjSum passive.anchors)
      (hq : q ∈ ports.disjSum passive.anchors) (hne : p ≠ q) :
      Disjoint (boxes p).finsetCells (boxes q).finsetCells :=
    (hG.separated p hp q hq hne).disjoint_finsetCells (by positivity)
  have hNest (p : ι) (hp : p ∈ ports) : (car p).IsNestedIn B := hG.nested _ (htagL hp)
  have hCW (p : ι) : (packet p).footprints = (car p).finsetCells :=
    sidePortCarrierBoundary_footprints _ a ha _ _ _ _
  have hDisj : (ports : Set _).PairwiseDisjoint (fun p => (car p).finsetCells) := by
    intro p hp q hq hpq
    exact tagDisjoint (Sum.inl p) (Sum.inl q) (htagL hp) (htagL hq) (fun h => hpq (Sum.inl.inj h))
  have hPassCar (p : _) (hp : p ∈ ports) : Disjoint passive.footprints (car p).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨x, hx, hu⟩ := Finset.mem_biUnion.mp hu
    exact Finset.disjoint_left.mp
      (tagDisjoint (Sum.inr x) (Sum.inl p) (htagR hx) (htagL hp) (by simp)) hu hv
  have hSpec (p : _) (hp : p ∈ ports) :
      (packet p).Fits (car p).finsetCells H ∧ (packet p).prefix start = lower p ∪ hole p ∧
      Disjoint (lower p) (hole p) ∧ Disjoint (lower p ∪ hole p) (tail p) ∧
      (lower p ∪ hole p) ∪ tail p = c3 p ∧ FiniteRegionTiling P (lower p) := by
    have he : front p + depth p + (H - (front p + depth p)) = H := Nat.add_sub_of_le (hDepth p hp)
    have hfat (i : Fin 2) : (L : ℤ) ≤ (car p).upper i - (car p).lower i :=
      (Int.ofNat_le.mpr hLL).trans (hG.portThick _ (htagL hp) i)
    obtain ⟨hFit, hPre, _, hLH, hLT, hCover, hPos, _, _⟩ :=
      hLoc (origin p) a ha (sizes p) (lo p) (hi p) start (front p) (depth p) (H - (front p + depth p))
        (hlo p hp) (hhi p hp) hfat (hPeriod p hp) ((hFront p hp).imp_right (hLL.trans ·))
        (by rw [he]; exact hLL.trans hHeight) hPhase hStart
    rw [he] at hFit hLT hCover
    exact ⟨hFit, hPre, hLH, hLT, hCover, hPos⟩
  obtain ⟨active, hAnc, hFoot, hKind, hPrefix, hTails, _⟩ :=
    MultiDenseContextMovies.exists_boundary_family a ha ports packet (by simpa only [hCW] using hDisj)
  have hAt (x : Site 2) (hx : x ∈ active.anchors) :
      ∃ p ∈ ports, x ∈ (packet p).anchors ∧ active.height x = (packet p).height x := by
    rw [hAnc] at hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    exact ⟨p, hp, hx, hKind p hp x hx⟩
  specialize hPrefix start
  specialize hTails start H
  have hFoot' : active.footprints = ports.biUnion (fun p => (car p).finsetCells) := by
    simpa only [hCW] using hFoot
  have hCross : Disjoint passive.footprints active.footprints := by
    rw [hFoot']
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp (hPassCar p hp) hu hv
  let output := passive.append active hCross
  have hAct : active.Fits B.finsetCells H := by
    intro x hx
    obtain ⟨p, hp, hx', hxH⟩ := hAt x hx
    obtain ⟨hh, hC⟩ := (hSpec p hp).1 x hx'
    exact ⟨hxH ▸ hh, hC.trans (hNest p hp).finsetCells_subset⟩
  have hOut := Boundary.fits_append ha hCross hPass hAct
  have hFullSub (p : _) (hp : p ∈ ports) : c3 p ⊆ full := by
    intro u hu
    obtain ⟨hl, hh, hv⟩ := (mem_tailPrismCells _ _ _ u).mp hu
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh, (hNest p hp).finsetCells_subset hv⟩
  have hCar3 : (ports : Set _).PairwiseDisjoint c3 := by
    intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (hDisj hp hq hpq)
      ((mem_tailPrismCells _ _ _ u).mp hu).2.2 ((mem_tailPrismCells _ _ _ u).mp hv).2.2
  have hPass3 (p : _) (hp : p ∈ ports) : Disjoint parked (c3 p) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (hPassCar p hp)
      ((mem_tailPrismCells _ _ _ u).mp hu).2.2 ((mem_tailPrismCells _ _ _ u).mp hv).2.2
  have hLowerSub (p : _) (hp : p ∈ ports) : lower p ⊆ c3 p := by
    rw [← (hSpec p hp).2.2.2.2.1]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  have hHoleSub (p : _) (hp : p ∈ ports) : hole p ⊆ c3 p := by
    rw [← (hSpec p hp).2.2.2.2.1]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  have hTailSub (p : ι) (hp : p ∈ ports) : tail p ⊆ c3 p := by
    rw [← (hSpec p hp).2.2.2.2.1]
    exact Finset.subset_union_right
  have hOutside : outside = full \ (parked ∪ ports.biUnion c3) := by
    ext u
    simp only [outside, full, parked, c3, Finset.mem_sdiff, Finset.mem_union, mem_tailPrismCells,
      Finset.mem_biUnion]
    aesop
  have hBackground : FiniteRegionTiling P outside := by
    let tagged := ports.disjSum passive.anchors
    have he : tagged.biUnion (fun x => (boxes x).finsetCells) =
        ports.biUnion (fun p => (car p).finsetCells) ∪ passive.footprints := by
      ext u
      constructor
      · intro hu
        obtain ⟨p | x, hmem, hcell⟩ := Finset.mem_biUnion.mp hu
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, Finset.inl_mem_disjSum.mp hmem, hcell⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.inr_mem_disjSum.mp hmem, hcell⟩)
      · intro hu
        rcases Finset.mem_union.mp hu with hu | hu
        · obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
          exact Finset.mem_biUnion.mpr ⟨Sum.inl p, htagL hp, hu⟩
        · obtain ⟨x, hx, hu⟩ := Finset.mem_biUnion.mp hu
          exact Finset.mem_biUnion.mpr ⟨Sum.inr x, htagR hx, hu⟩
    have hCast : (E : ℤ) ≤ C := Int.ofNat_le.mpr hEL
    have h := hExt B tagged boxes (fun i => hCast.trans (hG.baseThick i)) hG.nested
      (fun t ht i => hCast.trans (hG.portThick t ht i))
      (fun t ht i => (hG.lowerGap t ht i).imp_right (hCast.trans ·))
      (fun t ht i => (hG.upperGap t ht i).imp_right (hCast.trans ·))
      (fun t ht s hs hne => by
        have hSep : (boxes t).SeparatedBy (boxes s) (6 * (C : ℤ)) := hG.separated t ht s hs hne
        obtain ⟨i, h | h⟩ := hSep
        exacts [⟨i, Or.inl (by omega)⟩, ⟨i, Or.inr (by omega)⟩])
      start H hDiv
    rw [he] at h
    exact h
  have hLow : FiniteRegionTiling P (ports.biUnion lower) := by
    apply FiniteRegionTiling.biUnion
    · intro p hp q hq hpq
      exact (hCar3 hp hq hpq).mono (hLowerSub p hp) (hLowerSub q hq)
    · exact fun p hp => (hSpec p hp).2.2.2.2.2
  have hOutsideLow : Disjoint outside (ports.biUnion lower) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
    rw [hOutside] at hu
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨p, hp, hLowerSub p hp hv⟩))
  have hPositive : FiniteRegionTiling P (stageRegion B.finsetCells passive output (ports.biUnion hole) start H) := by
    have hRes := variableSidePort_union_partition full parked outside ports c3 lower hole tail hCar3 hPass3
      hFullSub hOutside (fun p hp => ⟨(hSpec p hp).2.2.1, (hSpec p hp).2.2.2.1, (hSpec p hp).2.2.2.2.1⟩)
    unfold stageRegion output
    rw [passive.tail_append active ha hCross,
      ← Finset.union_assoc (passive.prefix start) (passive.tail start H) (active.tail start H),
      passive.reserves_of_stationary start H (fun x hx => (hPass x hx).1), hTails]
    change FiniteRegionTiling P (full \ (ports.biUnion hole ∪ (parked ∪ ports.biUnion tail)))
    rw [hRes]
    exact hBackground.union hLow hOutsideLow
  have hCharge : finiteRegionCharge P (active.prefix start) = finiteRegionCharge P (ports.biUnion hole) := by
    rw [hPrefix]
    have hSub (p : _) (hp : p ∈ ports) : (packet p).prefix start ⊆ c3 p := by
      rw [(hSpec p hp).2.1, ← (hSpec p hp).2.2.2.2.1]
      exact Finset.subset_union_left
    have hPair : (ports : Set _).PairwiseDisjoint (fun p => (packet p).prefix start) :=
      fun p hp q hq hpq => (hCar3 hp hq hpq).mono (hSub p hp) (hSub q hq)
    have hPair' : (ports : Set _).PairwiseDisjoint hole :=
      fun p hp q hq hpq => (hCar3 hp hq hpq).mono (hHoleSub p hp) (hHoleSub q hq)
    have sumLocal : finiteRegionCharge P (ports.biUnion (fun p => (packet p).prefix start)) =
        ∑ p ∈ ports, finiteRegionCharge P ((packet p).prefix start) := by
      unfold finiteRegionCharge
      exact Finset.sum_biUnion hPair
    have sumHole : finiteRegionCharge P (ports.biUnion hole) =
        ∑ p ∈ ports, finiteRegionCharge P (hole p) := by
      unfold finiteRegionCharge
      exact Finset.sum_biUnion hPair'
    rw [sumLocal, sumHole]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨_, hPre, hLH, _, _, hTile⟩ := hSpec p hp
    rw [hPre, finiteRegionCharge_union P _ _ hLH, hTile.charge_eq_zero, zero_add]
  refine ⟨active, hCross, hFoot', ?_, ?_, ?_, hCharge, ?_, hAnc, hKind⟩
  · intro x hx
    obtain ⟨p, hp, hx', he⟩ := hAt x hx
    exact ⟨p, hp, ((hSpec p hp).1 x hx').2, he⟩
  · intro x hx
    exact ⟨Finset.mem_union_left _ hx, by simp [Boundary.append, hx]⟩
  · have houtTail : output.tail start H = passive.tail start H ∪ active.tail start H :=
      passive.tail_append active ha hCross start H
    refine ⟨hPass, hOut, ?_, ?_, ?_, hPositive⟩
    · intro u hu
      obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
      exact hFullSub p hp (hHoleSub p hp hu)
    · rw [houtTail]
      apply Finset.disjoint_union_right.mpr
      refine ⟨passive.prefix_tail_disjoint start H, Finset.disjoint_left.mpr ?_⟩
      intro u hu hv
      obtain ⟨x, hx, hu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨y, hy, hv⟩ := Finset.mem_biUnion.mp hv
      exact Finset.disjoint_left.mp hCross
        (Finset.mem_biUnion.mpr ⟨x, hx, ((mem_tailPrismCells _ _ _ u).mp hu).2.2⟩)
        (Finset.mem_biUnion.mpr ⟨y, hy, ((mem_tailPrismCells _ _ _ u).mp hv).2.2⟩)
    · rw [houtTail, ← Finset.union_assoc,
        passive.reserves_of_stationary start H (fun x hx => (hPass x hx).1), hTails]
      change Disjoint (ports.biUnion hole) (parked ∪ ports.biUnion tail)
      apply Finset.disjoint_left.mpr
      intro u hu hv
      obtain ⟨p, hp, hph⟩ := Finset.mem_biUnion.mp hu
      have hpc := hHoleSub p hp hph
      rcases Finset.mem_union.mp hv with hpa | ht
      · exact Finset.disjoint_left.mp (hPass3 p hp) hpa hpc
      · obtain ⟨q, hq, hqt⟩ := Finset.mem_biUnion.mp ht
        by_cases h : p = q
        · subst q
          exact Finset.disjoint_left.mp (hSpec p hp).2.2.2.1 (Finset.mem_union_right _ hph) hqt
        · exact Finset.disjoint_left.mp (hCar3 hp hq h) hpc (hTailSub q hq hqt)
  · change Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (output.inventory M)) = _
    rw [show output.inventory M = passive.inventory M + active.inventory M from
      passive.append_inventory active ha M hCross]
    have hInv : Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (active.inventory M)) =
        finiteRegionCharge P (active.prefix start) :=
      bottomPortBoundary_inventory_charge hP M hM active.anchors (square a) active.height start hPhase hStart active rfl
    rw [map_add, map_add, hInv, hCharge]

set_option maxHeartbeats 1000000 in
/-- Absorb literal side ports at their independent fronts in one common
stage. Passive columns retain their anchors and heights. -/
theorem TwoAxisCondition.exists_variableSidePortBoundaryStage_threshold_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (B : HalfOpenLatticeBox 2) (ports : Finset ι)
      (origin : ι → Site 2) (sizes : ι → Box 2) (lo hi : ι → Fin 2 → ℕ)
      (depth : ι → ℕ) (a : ℕ) (_ha : 0 < a) (passive : Boundary a)
      (start : ℤ) (front : ι → ℕ) (H : ℕ),
      let car := fun p => macroGridBox (origin p) a (sizes p)
      let F := fun p => (regularBoxEnclosure (car p) a (lo p) (hi p)).finsetCells
      let hole := fun p => tailPrismCells (start + (front p : ℤ)) (depth p) (F p)
      BottomPortClearance C B (ports.disjSum passive.anchors) (Sum.elim car (square a)) →
      (∀ p ∈ ports, ∀ i, lo p i ≤ regularBoxWidth (car p) i / a) →
      (∀ p ∈ ports, ∀ i, hi p i ≤ regularBoxWidth (car p) i / a) →
      (∀ p ∈ ports, ∃ i, ((M : ℕ) : ℤ) ∣ (car p).upper i - (car p).lower i) →
      (∀ p ∈ ports, front p + depth p ≤ H) →
      (∀ p ∈ ports, front p = 0 ∨ C ≤ front p) → C ≤ H → (M : ℕ) ∣ H →
      passive.Fits B.finsetCells H →
      Nat.ModEq (M : ℕ) a 1 → start ≡ 0 [ZMOD (M : ℕ)] →
      ∃ (active : Boundary a) (hCross : Disjoint passive.footprints active.footprints),
        let holes := ports.biUnion hole
        let output := passive.append active hCross
        active.footprints = ports.biUnion (fun p => (car p).finsetCells) ∧
        (∀ x ∈ active.anchors, ∃ p ∈ ports,
          (square a x).finsetCells ⊆ (car p).finsetCells ∧
          active.height x = if (square a x).finsetCells ⊆ F p then front p + depth p else front p) ∧
        (∀ x ∈ passive.anchors, x ∈ output.anchors ∧ output.height x = passive.height x) ∧
        PositiveBoundaryStage P B.finsetCells passive output holes start H ∧
        finiteRegionCharge P (active.prefix start) = finiteRegionCharge P holes ∧
        Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (output.inventory M)) =
          Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (passive.inventory M)) +
            finiteRegionCharge P holes := by
  obtain ⟨C, hC, hEmit⟩ := hP.exists_variableSidePortBoundaryStage_with_packets_three M hM
  refine ⟨C, hC, ?_⟩
  intro ι B ports origin sizes lo hi depth a ha passive start front H
  dsimp only
  intro hG hlo hhi hPeriod hDepth hFront hHeight hDiv hPass hPhase hStart
  obtain ⟨active, hCross, hFoot, hAt, hKeep, hStage, hCharge, hInventory, _, _⟩ :=
    hEmit B ports origin sizes lo hi depth a ha passive start front H
      hG hlo hhi hPeriod hDepth hFront hHeight hDiv hPass hPhase hStart
  exact ⟨active, hCross, hFoot, hAt, hKeep, hStage, hCharge, hInventory⟩

set_option maxHeartbeats 1000000 in
/-- Place and schedule an entire physical event cluster, then absorb it
in one period-aligned positive stage. The extra region is the literal
union at the original absolute port heights. -/
theorem TwoAxisCondition.exists_physicalSidePortClusterStage_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (ports : Finset ι) (B : HalfOpenLatticeBox 2)
      (F : ι → HalfOpenLatticeBox 2) (normal : ι → Fin 2) (upper : ι → Bool)
      (count : ι → Fin 2 → ℕ) (level : ι → ℤ) (depth : ι → ℕ)
      (a : ℕ) (_ha : 0 < a) (passive : Boundary a) (G : ℤ) (parkingBound : ℕ),
      ports.Nonempty →
      BottomPortClearance C B passive.anchors (square a) →
      (∀ x ∈ passive.anchors, passive.height x ≤ parkingBound) →
      (∀ p ∈ ports, ∀ i, count p i ≤ M) →
      (∀ p ∈ ports, ∀ i, (F p).upper i - (F p).lower i = ((a * count p i : ℕ) : ℤ)) →
      (∀ p ∈ ports, SidePortOnFace B (F p) (normal p) (upper p)) →
      (∀ i, ((a * (3 * M) : ℕ) : ℤ) + (C : ℤ) ≤ B.upper i - B.lower i) →
      (∀ p ∈ ports, ∀ i ≠ normal p,
        B.lower i + ((a * M : ℕ) : ℤ) + (C : ℤ) ≤ (F p).lower i ∧
        (F p).upper i + 2 * ((a * M : ℕ) : ℤ) + (C : ℤ) ≤ B.upper i) →
      C ≤ a * (3 * M) →
      ((eventPhysicalHull (fun j => sidePortEvent (level j) (depth j)) ports).width : ℤ) < G →
      6 * (C : ℤ) + 2 * ((a * (3 * M) : ℕ) : ℤ) ≤ G →
      (∀ p ∈ ports, ∀ q ∈ ports, p ≠ q →
        sourceWindowsClear G (tailPrismBox (level p) (depth p) (F p))
          (tailPrismBox (level q) (depth q) (F q))) →
      (∀ p ∈ ports, ∀ x ∈ passive.anchors,
        sourceWindowsClear (6 * (C : ℤ) + ((a * (3 * M) : ℕ) : ℤ)) (F p) (square a x)) →
      Nat.ModEq (M : ℕ) a 1 →
      let hull := eventPhysicalHull (fun j => sidePortEvent (level j) (depth j)) ports
      let margin := max C parkingBound
      let A := fun p => sidePortCarrier B (F p) a M (normal p) (upper p)
      let holes := ports.biUnion (fun p => tailPrismCells (level p) (depth p) (F p).finsetCells)
      ∃ (start : ℤ) (H : ℕ) (front : ι → ℕ) (active : Boundary a)
        (hCross : Disjoint passive.footprints active.footprints),
        let output := passive.append active hCross
        start ≡ 0 [ZMOD (M : ℕ)] ∧ (M : ℕ) ∣ H ∧ H ≤ hull.width + 2 * margin + 2 * M ∧
        (∀ p ∈ ports, start + (front p : ℤ) = level p ∧
          margin ≤ front p ∧ front p + depth p + margin ≤ H) ∧
        active.footprints = ports.biUnion (fun p => (A p).finsetCells) ∧
        (∀ x ∈ active.anchors, ∃ p ∈ ports,
          (square a x).finsetCells ⊆ (A p).finsetCells ∧
          active.height x =
            if (square a x).finsetCells ⊆ (F p).finsetCells then front p + depth p else front p) ∧
        (∀ x ∈ passive.anchors, x ∈ output.anchors ∧ output.height x = passive.height x) ∧
        PositiveBoundaryStage P B.finsetCells passive output holes start H ∧
        Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (output.inventory M)) =
          Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (passive.inventory M)) +
            finiteRegionCharge P holes := by
  obtain ⟨C, hC, hEmit⟩ := hP.exists_variableSidePortBoundaryStage_threshold_three M hM
  refine ⟨C, hC, ?_⟩
  intro ι ports B F normal upper count level depth a ha passive G parkingBound hNonempty hPass hParking
    hCount hF hFace hB hTang hFat hRange hG hSep hSparse hPhase
  let margin := max C parkingBound
  let A (p : ι) := sidePortCarrier B (F p) a M (normal p) (upper p)
  let origin (p : ι) := sidePortCarrierOrigin B (F p) a M (normal p) (upper p)
  let lo (p : ι) := sidePortCutLower M (normal p) (upper p) (count p)
  let hi (p : ι) := sidePortCutUpper M (normal p) (upper p) (count p)
  let holes := ports.biUnion (fun p => tailPrismCells (level p) (depth p) (F p).finsetCells)
  obtain ⟨hTagged, hlo, hhi, hGrid, hPeriodic, _⟩ :=
    sidePort_prepare_cluster ports B F normal upper count level depth a C M ha passive G
      hPass hCount hF hFace hB hTang hFat hRange hG hSep hSparse
  obtain ⟨start, H, front, hStartDiv, hHDiv, hBound, hTimes, _⟩ :=
    exists_sidePortClusterAlignedStage ports level depth M margin M.pos
  have hStart : start ≡ 0 [ZMOD (M : ℕ)] := Int.modEq_zero_iff_dvd.mpr hStartDiv
  have hHeight : margin ≤ H := by
    obtain ⟨p, hp⟩ := hNonempty
    exact (Nat.le_add_left _ _).trans (hTimes p hp).2.2
  have hFits : passive.Fits B.finsetCells H := by
    intro x hx
    exact ⟨(hParking x hx).trans ((le_max_right _ _).trans hHeight), (hPass.nested x hx).finsetCells_subset⟩
  obtain ⟨active, hCross, hFoot, hTypes, hKeep, hStage, _, hCharge⟩ :=
    hEmit B ports origin (fun _ => sidePortGridSize M) lo hi depth a ha passive start front H
      hTagged hlo hhi (fun p hp => ⟨0, hPeriodic p hp 0⟩)
      (fun p hp => (Nat.le_add_right _ _).trans (hTimes p hp).2.2)
      (fun p hp => Or.inr ((le_max_left _ _).trans (hTimes p hp).2.1))
      ((le_max_left _ _).trans hHeight) hHDiv hFits hPhase hStart
  let physical (p : ι) := (regularBoxEnclosure (A p) a (lo p) (hi p)).finsetCells
  let relativeHoles := ports.biUnion (fun p => tailPrismCells (start + (front p : ℤ)) (depth p) (physical p))
  have he : relativeHoles = holes := by
    apply Finset.biUnion_congr rfl
    intro p hp
    dsimp only [physical]
    rw [(hTimes p hp).1, hGrid p hp]
  let output := passive.append active hCross
  have hStage' : PositiveBoundaryStage P B.finsetCells passive output relativeHoles start H := hStage
  have hCharge' : Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (output.inventory M)) =
      Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (passive.inventory M)) +
        finiteRegionCharge P relativeHoles := hCharge
  rw [he] at hStage' hCharge'
  refine ⟨start, H, front, active, hCross, hStart, hHDiv, hBound, hTimes, hFoot, ?_, hKeep, hStage', hCharge'⟩
  intro x hx
  obtain ⟨p, hp, hSub, hh⟩ := hTypes x hx
  change active.height x = (if (square a x).finsetCells ⊆ physical p then front p + depth p else front p) at hh
  have hPhysical : physical p = (F p).finsetCells := congrArg HalfOpenLatticeBox.finsetCells (hGrid p hp)
  refine ⟨p, hp, hSub, ?_⟩
  by_cases h : (square a x).finsetCells ⊆ (F p).finsetCells
  · have h' : (square a x).finsetCells ⊆ physical p := hPhysical.symm ▸ h
    simpa only [if_pos h, if_pos h'] using hh
  · have h' : ¬ (square a x).finsetCells ⊆ physical p := fun hh' => h (hPhysical ▸ hh')
    simpa only [if_neg h, if_neg h'] using hh

end ContinuousRectangleTilings


