import Theorems.RectangleTilingsChartJointCapOpenPorts

/-! Literal outlets of the prepared cap chart, including protected
array footprints among the actual collar interiors. -/

set_option autoImplicit false
set_option maxHeartbeats 9900000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem TwoAxisCondition.exists_preparedCollaredCapPorts_far_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ V ∈ P, ∀ j, (V j : ℕ) ∣ (M : ℕ)) (floor : ℕ) :
    ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ minimum : ℕ, ∃ radius : ℤ, 0 < radius ∧
    ∀ {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3) (E F : ι → HalfOpenLatticeBox 3)
      (movie : Fin 4) (start : ℤ) (height width limit count pad : ℕ) (space : ℤ) (far : ℕ),
    let core := B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)
    let physical := I.biUnion (fun p => (F p).finsetCells)
    ∀ (H : AuxiliaryBasePrimitiveCover M width limit core)
      (baseline : Fin H.count → Site 3)
      (S : ∀ p : ↥I, CapCollarPrimitives P M movie start height radius space (E p.val) (F p.val)),
    let slots := Σ p : ↥I, Fin (S p).count
    let keys := Fin H.count ⊕ slots
    let own : keys → Fin 3 := Sum.elim H.normal (fun p => (S p.1).normal p.2)
    let box : keys → HalfOpenLatticeBox 3 := Sum.elim H.box (fun p => (S p.1).box p.2)
    I.card ≤ count → minimum ≤ height →
    (∀ p ∈ I, (F p).IsNestedIn (E p) ∧ (E p).IsNestedIn B ∧ ∀ j, (E p).lower j < (E p).upper j) →
    ((I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells) →
    (∀ p, ∀ j ≠ H.normal p, (H.box p).lower j + radius ≤ baseline p j ∧
      baseline p j + radius < (H.box p).upper j ∧ (M : ℤ) ∣ baseline p j - (H.box p).lower j) →
    (∀ p ∈ I, ∀ Q : HalfOpenLatticeBox 3, Q.IsNestedIn B → (∀ j, Q.lower j < Q.upper j) →
      Q.SeparatedBy (E p) 0 → Q.SeparatedBy (F p) space) →
    (∀ p : keys, let j := own p
      (pad : ℤ) ≤ (box p).upper j - (box p).lower j ∧
      ((box p).lower j = B.lower j ∨ (pad : ℤ) ≤ (box p).lower j - B.lower j) ∧
      ((box p).upper j = B.upper j ∨ (pad : ℤ) ≤ B.upper j - (box p).upper j) ∧
      ((far : ℤ) ≤ (box p).lower j - B.lower j ∨ (far : ℤ) ≤ B.upper j - (box p).upper j)) →
    ∃ U : Finset (Site 4), ∃ ports : LiteralMoviePorts M movie (start + (height : ℤ)) (C + (M : ℕ))
      (limit + 6 * count) true U,
    let body := extrudedRegion movie start height (B.finsetCells \ physical)
    (0 < H.count → 0 < ports.count) ∧
    (∀ p j, j ≠ ports.normal p → (C : ℤ) ≤ (ports.box p).upper j - (ports.box p).lower j) ∧
    Pairwise (fun p q => (ports.footprint p).SeparatedBy (ports.footprint q) guard) ∧
    (∀ p q, q ∈ I → (ports.footprint p).SeparatedBy (F q) space) ∧
    (∀ p (q : ↥I), (S q).count = 0 → (ports.footprint p).SeparatedBy (E q.val) 0) ∧
    (∀ p j, movie.succAbove j ≠ ports.normal p →
      B.lower j + guard ≤ (ports.footprint p).lower j ∧ (ports.footprint p).upper j + guard ≤ B.upper j) ∧
    (∀ p j, movie.succAbove j = ports.normal p →
      (pad : ℤ) ≤ (ports.footprint p).upper j - (ports.footprint p).lower j ∧
      ((ports.footprint p).lower j = B.lower j ∨ (pad : ℤ) ≤ (ports.footprint p).lower j - B.lower j) ∧
      ((ports.footprint p).upper j = B.upper j ∨ (pad : ℤ) ≤ B.upper j - (ports.footprint p).upper j) ∧
      ((far : ℤ) ≤ (ports.footprint p).lower j - B.lower j ∨ (far : ℤ) ≤ B.upper j - (ports.footprint p).upper j)) ∧
    U ⊆ body ∧ FiniteRegionTiling P (body \ U) := by
  obtain ⟨C, hC, hFloor, choose⟩ := hP.exists_jointCollaredCapExports_widthFirst_four M hM floor
  refine ⟨C, hC, hFloor, ?_⟩
  intro guard hGuard
  obtain ⟨minimum, radius, hRadius, fill⟩ := choose guard hGuard
  refine ⟨minimum, radius, hRadius, ?_⟩
  intro ι I B E F movie start height width limit count pad space far core physical H baseline S slots keys own box
    hCount hMin hNest hSep hBase hOutside hNormal
  have hCor : core = core \ (∅ : Finset (Site 3)) := Finset.sdiff_empty.symm
  let H' := H.castRegion hCor
  obtain ⟨Q, hShape, hPiece, hPair, hLocal, _, hSub, hTile, hWalls⟩ := fill I B E F movie start height
    width limit space ∅ hMin (fun p hp => (hNest p hp).1.finsetCells_subset)
    (fun p hp => (hNest p hp).2.1.finsetCells_subset) hSep (Finset.empty_subset _) H' baseline S hBase
  let normal (p : keys) : Fin 4 := movie.succAbove (own p)
  have hN : Fintype.card keys ≤ limit + 6 * count := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
    have hn : (∑ p : ↥I, Fintype.card (Fin (S p).count)) ≤ 6 * I.card := by
      calc
        _ ≤ ∑ _ : ↥I, 6 := Finset.sum_le_sum fun p _ => by simpa only [Fintype.card_fin] using (S p).count_le
        _ = _ := by simp [Nat.mul_comm]
    exact Nat.add_le_add H.count_le (hn.trans (Nat.mul_le_mul_left 6 hCount))
  obtain ⟨ports, hWidths, hPortPair, e, he⟩ :=
    exists_literalTopPorts_of_protectedBoxes M movie (start + (height : ℤ)) C (limit + 6 * count) hC
      Q normal guard hGuard hN (fun _ => Fin.succAbove_ne _ _)
      (fun p => (hShape p).2.2.1) (fun p => (hShape p).2.2.2.1)
      (fun p j hj => (hShape p).2.2.2.2.2 j hj) (fun p => (hShape p).2.2.2.2.1) hPair
  let foot (p : keys) := projectedLatticeBox (Q p) movie
  have hPos (p : keys) (j : Fin 4) : (Q p).lower j < (Q p).upper j := by
    by_cases h : j = normal p
    · subst j
      exact (hShape p).2.2.1
    · exact sub_pos.mp ((Int.ofNat_lt.mpr hC).trans_le ((hShape p).2.2.2.2.2 j h).1)
  have hFootPos (p : keys) (j : Fin 3) : (foot p).lower j < (foot p).upper j := hPos p (movie.succAbove j)
  have hFootSub (p : keys) : (foot p).finsetCells ⊆ (box p).finsetCells :=
    projectedLatticeBox_cells_subset_of_extruded movie start height _ (hPos p movie) (hPiece p)
  have hCore (p : Fin H.count) : (H.box p).finsetCells ⊆ core := by
    calc
      _ ⊆ Finset.univ.biUnion (fun q => (H.box q).finsetCells) :=
        Finset.subset_biUnion_of_mem _ (Finset.mem_univ p)
      _ = core := H.cover
  have hCollar (p : slots) : ((S p.1).box p.2).finsetCells ⊆ (E p.1.val).finsetCells := by
    calc
      _ ⊆ (Finset.univ.biUnion (fun q => ((S p.1).box q).finsetCells)) ∪ (S p.1).direct :=
        (Finset.subset_biUnion_of_mem _ (Finset.mem_univ p.2)).trans Finset.subset_union_left
      _ = (E p.1.val).finsetCells \ (F p.1.val).finsetCells := (S p.1).cover
      _ ⊆ (E p.1.val).finsetCells := Finset.sdiff_subset
  have hHost (p : keys) : (box p).finsetCells ⊆ B.finsetCells := by
    rcases p with p | p
    · exact (hCore p).trans Finset.sdiff_subset
    · exact (hCollar p).trans (hNest p.1.val p.1.property).2.1.finsetCells_subset
  have hSafe (p : keys) (q : ι) (hq : q ∈ I) : (foot p).SeparatedBy (F q) space := by
    have outside (hDis : Disjoint (foot p).finsetCells (E q).finsetCells) : (foot p).SeparatedBy (F q) space := by
      apply hOutside q hq _ (HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset (hFootPos p)
        ((hFootSub p).trans (hHost p))) (hFootPos p)
      apply HalfOpenLatticeBox.separatedBy_zero_of_cells_disjoint (hFootPos p) (hNest q hq).2.2
      exact Set.disjoint_left.mpr fun u hu hv => Finset.disjoint_left.mp hDis
        (((foot p).mem_finsetCells_iff u).mpr hu) (((E q).mem_finsetCells_iff u).mpr hv)
    rcases p with p | p
    · have hd : Disjoint core (I.biUnion fun t => (E t).finsetCells) := Finset.sdiff_disjoint
      exact outside (hd.mono ((hFootSub (.inl p)).trans (hCore p))
        (Finset.subset_biUnion_of_mem (fun t => (E t).finsetCells) hq))
    · by_cases h : p.1.val = q
      · subst q
        exact hLocal p
      · exact outside ((hSep p.1.property hq h).mono_left ((hFootSub (.inr p)).trans (hCollar p)))
  have hTransfer (p : Fin ports.count) : ports.footprint p = foot (e p) := by
    change projectedLatticeBox (ports.box p) movie = projectedLatticeBox (Q (e p)) movie
    rw [(he p).1]
  have hNoOutlet (p : keys) (q : ↥I) (hq : (S q).count = 0) :
      (foot p).SeparatedBy (E q.val) 0 := by
    apply HalfOpenLatticeBox.separatedBy_zero_of_cells_disjoint (hFootPos p) (hNest q.val q.property).2.2
    have hd : Disjoint (foot p).finsetCells (E q.val).finsetCells := by
      rcases p with p | p
      · have hd : Disjoint core (I.biUnion fun t => (E t).finsetCells) := Finset.sdiff_disjoint
        exact hd.mono ((hFootSub (.inl p)).trans (hCore p))
          (Finset.subset_biUnion_of_mem (fun t => (E t).finsetCells) q.property)
      · by_cases h : p.1.val = q.val
        · have he : p.1 = q := Subtype.ext h
          have hz : (S p.1).count = 0 := he.symm ▸ hq
          exact ((Nat.not_lt_zero p.2.val) (hz ▸ p.2.isLt)).elim
        · exact (hSep p.1.property q.property h).mono_left ((hFootSub (.inr p)).trans (hCollar p))
    exact Set.disjoint_left.mpr fun u hu hv => Finset.disjoint_left.mp hd
      (((foot p).mem_finsetCells_iff u).mpr hu) (((E q.val).mem_finsetCells_iff u).mpr hv)
  have hBounds (p : keys) (j : Fin 3) (hj : j = own p) :
      (foot p).lower j = (box p).lower j ∧ (foot p).upper j = (box p).upper j := by
    subst j
    exact ⟨(hShape p).1, (hShape p).2.1⟩
  have hHostPos (p : keys) (j : Fin 3) : (box p).lower j < (box p).upper j := by
    by_cases hj : j = own p
    · obtain ⟨hl, hu⟩ := hBounds p j hj
      rw [← hl, ← hu]
      exact hFootPos p j
    · have hn := hWalls p j hj
      have hf := hFootPos p j
      change (box p).lower j + guard ≤ (foot p).lower j ∧ (foot p).upper j + guard ≤ (box p).upper j at hn
      omega
  refine ⟨_, ports, ?_, hWidths, hPortPair, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hH
    exact Nat.zero_lt_of_lt (e.symm (Sum.inl ⟨0, hH⟩)).isLt
  · intro p q hq
    rw [hTransfer p]
    exact hSafe (e p) q hq
  · intro p q hq
    rw [hTransfer p]
    exact hNoOutlet (e p) q hq
  · intro p j hj
    have hOwn : j ≠ own (e p) := fun h => hj ((congrArg movie.succAbove h).trans (he p).2.symm)
    have hB := (HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset (hHostPos (e p)) (hHost (e p))) j
    have hw := hWalls (e p) j hOwn
    rw [hTransfer p]
    change (box (e p)).lower j + guard ≤ (foot (e p)).lower j ∧
      (foot (e p)).upper j + guard ≤ (box (e p)).upper j at hw
    exact ⟨by omega, by omega⟩
  · intro p j hj
    have hOwn : j = own (e p) := Fin.succAbove_right_injective (hj.trans (he p).2)
    obtain ⟨hl, hu⟩ := hBounds (e p) j hOwn
    rw [hTransfer p, hl, hu]
    exact hOwn.symm ▸ hNormal (e p)
  · simpa only [show extrudedRegion movie start height (∅ : Finset (Site 3)) = ∅ by simp [extrudedRegion],
      Finset.empty_union] using hSub
  · simpa only [show extrudedRegion movie start height (∅ : Finset (Site 3)) = ∅ by simp [extrudedRegion],
      Finset.empty_union] using hTile

theorem TwoAxisCondition.exists_preparedCollaredCapPorts_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ V ∈ P, ∀ j, (V j : ℕ) ∣ (M : ℕ)) (floor : ℕ) :
    ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ minimum : ℕ, ∃ radius : ℤ, 0 < radius ∧
    ∀ {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3) (E F : ι → HalfOpenLatticeBox 3)
      (movie : Fin 4) (start : ℤ) (height width limit count pad : ℕ) (space : ℤ),
    let core := B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)
    let physical := I.biUnion (fun p => (F p).finsetCells)
    ∀ (H : AuxiliaryBasePrimitiveCover M width limit core)
      (baseline : Fin H.count → Site 3)
      (S : ∀ p : ↥I, CapCollarPrimitives P M movie start height radius space (E p.val) (F p.val)),
    let slots := Σ p : ↥I, Fin (S p).count
    let keys := Fin H.count ⊕ slots
    let own : keys → Fin 3 := Sum.elim H.normal (fun p => (S p.1).normal p.2)
    let box : keys → HalfOpenLatticeBox 3 := Sum.elim H.box (fun p => (S p.1).box p.2)
    I.card ≤ count → minimum ≤ height →
    (∀ p ∈ I, (F p).IsNestedIn (E p) ∧ (E p).IsNestedIn B ∧ ∀ j, (E p).lower j < (E p).upper j) →
    ((I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells) →
    (∀ p, ∀ j ≠ H.normal p, (H.box p).lower j + radius ≤ baseline p j ∧
      baseline p j + radius < (H.box p).upper j ∧ (M : ℤ) ∣ baseline p j - (H.box p).lower j) →
    (∀ p ∈ I, ∀ Q : HalfOpenLatticeBox 3, Q.IsNestedIn B → (∀ j, Q.lower j < Q.upper j) →
      Q.SeparatedBy (E p) 0 → Q.SeparatedBy (F p) space) →
    (∀ p : keys, let j := own p
      (pad : ℤ) ≤ (box p).upper j - (box p).lower j ∧
      ((box p).lower j = B.lower j ∨ (pad : ℤ) ≤ (box p).lower j - B.lower j) ∧
      ((box p).upper j = B.upper j ∨ (pad : ℤ) ≤ B.upper j - (box p).upper j) ∧
      ((pad : ℤ) ≤ (box p).lower j - B.lower j ∨ (pad : ℤ) ≤ B.upper j - (box p).upper j)) →
    ∃ U : Finset (Site 4), ∃ ports : LiteralMoviePorts M movie (start + (height : ℤ)) (C + (M : ℕ))
      (limit + 6 * count) true U,
    let body := extrudedRegion movie start height (B.finsetCells \ physical)
    (0 < H.count → 0 < ports.count) ∧
    (∀ p j, j ≠ ports.normal p → (C : ℤ) ≤ (ports.box p).upper j - (ports.box p).lower j) ∧
    Pairwise (fun p q => (ports.footprint p).SeparatedBy (ports.footprint q) guard) ∧
    (∀ p q, q ∈ I → (ports.footprint p).SeparatedBy (F q) space) ∧
    (∀ p (q : ↥I), (S q).count = 0 → (ports.footprint p).SeparatedBy (E q.val) 0) ∧
    (∀ p j, movie.succAbove j ≠ ports.normal p →
      B.lower j + guard ≤ (ports.footprint p).lower j ∧ (ports.footprint p).upper j + guard ≤ B.upper j) ∧
    (∀ p j, movie.succAbove j = ports.normal p →
      (pad : ℤ) ≤ (ports.footprint p).upper j - (ports.footprint p).lower j ∧
      ((ports.footprint p).lower j = B.lower j ∨ (pad : ℤ) ≤ (ports.footprint p).lower j - B.lower j) ∧
      ((ports.footprint p).upper j = B.upper j ∨ (pad : ℤ) ≤ B.upper j - (ports.footprint p).upper j) ∧
      ((pad : ℤ) ≤ (ports.footprint p).lower j - B.lower j ∨ (pad : ℤ) ≤ B.upper j - (ports.footprint p).upper j)) ∧
    U ⊆ body ∧ FiniteRegionTiling P (body \ U) := by
  obtain ⟨C, hC, hFloor, prepare⟩ := hP.exists_preparedCollaredCapPorts_far_four M hM floor
  refine ⟨C, hC, hFloor, fun guard hGuard => ?_⟩
  obtain ⟨minimum, radius, hRadius, fill⟩ := prepare guard hGuard
  refine ⟨minimum, radius, hRadius, ?_⟩
  intro ι I B E F movie start height width limit count pad space core physical H baseline S slots keys own box
  exact fill I B E F movie start height width limit count pad space pad H baseline S

end ContinuousRectangleTilings
