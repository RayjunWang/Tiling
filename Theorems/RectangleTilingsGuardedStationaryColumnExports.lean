import Theorems.RectangleTilingsJointCollaredCap
import Theorems.RectangleTilingsLiteralProtectedTopPorts
import Theorems.RectangleTilingsMixedCapCollars
import Theorems.RectangleTilingsChartJointCapOpenPorts

/-! A stationary row tail with protected outlets and no additional array
birth. The live original array columns are the protected physical holes. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace ContinuousRectangleTilings

open ProjectedArray

theorem TwoAxisCondition.exists_guardedStationaryColumnExports_widthFirst_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (floor : ℕ) :
    ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ heightFloor primitiveWidth : ℕ, ∃ radius : ℤ, 0 < radius ∧
      ∀ {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3) (F E : ι → HalfOpenLatticeBox 3)
        (movie : Fin 4) (start : ℤ) (height bound : ℕ) (space : ℤ),
      heightFloor ≤ height →
      (∀ p ∈ I, (F p).IsNestedIn (E p)) → (∀ p ∈ I, (E p).IsNestedIn B) →
      (∀ p ∈ I, ∀ j, (E p).lower j < (E p).upper j) →
      ((I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells) →
      (∀ p ∈ I, ∀ Q : HalfOpenLatticeBox 3, Q.IsNestedIn B → (∀ j, Q.lower j < Q.upper j) →
        Q.SeparatedBy (E p) 0 → Q.SeparatedBy (F p) space) →
      let core := B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)
      let body := extrudedRegion movie start height (B.finsetCells \ I.biUnion (fun p => (F p).finsetCells))
      ∀ (cover : AuxiliaryBasePrimitiveCover M primitiveWidth bound core),
      (∀ p : ↥I, CapCollarPrimitives P M movie start height radius space (E p.val) (F p.val)) →
      ∃ U : Finset (Site 4), ∃ S : LiteralMoviePorts M movie (start + (height : ℤ))
          (C + (M : ℕ)) (bound + 6 * I.card) true U,
        (∀ p j, j ≠ S.normal p → (C : ℤ) ≤ (S.box p).upper j - (S.box p).lower j ∧
          (S.box p).upper j - (S.box p).lower j < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun p q => (S.footprint p).SeparatedBy (S.footprint q) guard) ∧
        (∀ p q, q ∈ I → (S.footprint p).SeparatedBy (F q) space) ∧
        U ⊆ body ∧ FiniteRegionTiling P (body \ U) := by
  classical
  obtain ⟨C, hC, hFloor, build⟩ := hP.exists_jointCollaredCapExports_widthFirst_four M hM floor
  refine ⟨C, hC, hFloor, ?_⟩
  intro guard hGuard
  obtain ⟨heightFloor, radius, hRad, build⟩ := build guard hGuard
  let primitiveWidth := (2 * radius + (M : ℤ)).toNat + 1
  have hWidth : 2 * radius + (M : ℤ) < (primitiveWidth : ℤ) := by
    have hn : 0 ≤ 2 * radius + (M : ℤ) := by positivity
    dsimp only [primitiveWidth]
    rw [Nat.cast_add, Int.toNat_of_nonneg hn]
    omega
  refine ⟨heightFloor, primitiveWidth, radius, hRad, ?_⟩
  intro ι I B F E movie start height bound space hHeight hF hE hEPos hApart hAway core body cover collars
  let cover₀ : AuxiliaryBasePrimitiveCover M primitiveWidth bound (core \ ∅) :=
    cover.castRegion Finset.sdiff_empty.symm
  let offset := roundUpMultiple (M : ℕ) radius
  obtain ⟨hd, hl, hu⟩ := roundUpMultiple_spec M.pos radius
  change radius ≤ offset at hl
  change offset < radius + (M : ℤ) at hu
  let baseline (p : Fin cover₀.count) (j : Fin 3) := (cover₀.box p).lower j + offset
  have hBaseline (p : Fin cover₀.count) (j : Fin 3) (hj : j ≠ cover₀.normal p) :
      (cover₀.box p).lower j + radius ≤ baseline p j ∧
        baseline p j + radius < (cover₀.box p).upper j ∧
          (M : ℤ) ∣ baseline p j - (cover₀.box p).lower j := by
    have hp := (cover₀.geometry p).transverseFat j hj
    dsimp only [baseline]
    rw [add_sub_cancel_left]
    exact ⟨by omega, by omega, hd⟩
  obtain ⟨D, hShape, hSub, hSep, hLocal, _, hInside, hPos, _⟩ :=
    build I B E F movie start height primitiveWidth bound space ∅ hHeight
      (fun p hp => (hF p hp).finsetCells_subset) (fun p hp => (hE p hp).finsetCells_subset)
      hApart (Finset.empty_subset _) cover₀ baseline collars hBaseline
  let slots := Σ p : ↥I, Fin (collars p).count
  let keys := Fin cover₀.count ⊕ slots
  let normal (p : keys) := movie.succAbove (Sum.elim cover₀.normal (fun q : slots => (collars q.1).normal q.2) p)
  have hSlots : Fintype.card slots ≤ 6 * I.card := by
    change Fintype.card (Σ p : ↥I, Fin (collars p).count) ≤ _
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ p : ↥I, (6 : ℕ) := Finset.sum_le_sum (fun p _ => by rw [Fintype.card_fin]; exact (collars p).count_le)
      _ = 6 * I.card := by simp [Nat.mul_comm]
  have hCount : Fintype.card keys ≤ bound + 6 * I.card := by
    change Fintype.card (Fin cover₀.count ⊕ slots) ≤ _
    rw [Fintype.card_sum, Fintype.card_fin]
    exact Nat.add_le_add cover₀.count_le hSlots
  obtain ⟨S, _, hPortsSep, e, hRead⟩ :=
    exists_literalTopPorts_of_protectedBoxes M movie (start + (height : ℤ)) C (bound + 6 * I.card) hC
      D normal guard hGuard hCount (fun _ => Fin.succAbove_ne _ _)
      (fun p => (hShape p).2.2.1) (fun p => (hShape p).2.2.2.1)
      (fun p j hj => (hShape p).2.2.2.2.2 j hj) (fun p => (hShape p).2.2.2.2.1) hSep
  let primitive (p : keys) := Sum.elim cover₀.box (fun q : slots => (collars q.1).box q.2) p
  let footprint (p : keys) := projectedLatticeBox (D p) movie
  have hDP (p : keys) (j : Fin 4) : (D p).lower j < (D p).upper j := by
    by_cases hj : j = normal p
    · subst j
      exact (hShape p).2.2.1
    · exact sub_pos.mp ((Int.ofNat_lt.mpr hC).trans_le ((hShape p).2.2.2.2.2 j hj).1)
  have hFP (p : keys) (j : Fin 3) : (footprint p).lower j < (footprint p).upper j :=
    hDP p (movie.succAbove j)
  have hFoot (p : keys) : (footprint p).finsetCells ⊆ (primitive p).finsetCells :=
    projectedLatticeBox_cells_subset_of_extruded movie start height _ (hDP p movie) (hSub p)
  have hCore (p : Fin cover₀.count) : (cover₀.box p).finsetCells ⊆ core := by
    have h := Finset.subset_biUnion_of_mem (fun q => (cover₀.box q).finsetCells) (Finset.mem_univ p)
    rw [cover₀.cover] at h
    exact h.trans Finset.sdiff_subset
  have hCollar (p : slots) : ((collars p.1).box p.2).finsetCells ⊆ (E p.1.val).finsetCells := by
    refine Finset.Subset.trans ?_ (Finset.sdiff_subset :
      (E p.1.val).finsetCells \ (F p.1.val).finsetCells ⊆ (E p.1.val).finsetCells)
    rw [← (collars p.1).cover]
    exact (Finset.subset_biUnion_of_mem (fun q => ((collars p.1).box q).finsetCells)
      (Finset.mem_univ p.2)).trans Finset.subset_union_left
  have hClear (p : keys) (q : ι) (hq : q ∈ I) : (footprint p).SeparatedBy (F q) space := by
    have outside (hB : (footprint p).finsetCells ⊆ B.finsetCells)
        (hD : Disjoint (footprint p).finsetCells (E q).finsetCells) : (footprint p).SeparatedBy (F q) space := by
      apply hAway q hq _ (HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset (hFP p) hB) (hFP p)
      apply HalfOpenLatticeBox.separatedBy_zero_of_cells_disjoint (hFP p) (hEPos q hq)
      exact Set.disjoint_left.mpr fun v hv hw => Finset.disjoint_left.mp hD
        (((footprint p).mem_finsetCells_iff v).mpr hv) (((E q).mem_finsetCells_iff v).mpr hw)
    cases p with
    | inl p =>
      have hU := (hFoot (.inl p)).trans (hCore p)
      apply outside (hU.trans Finset.sdiff_subset)
      have hd : Disjoint core (I.biUnion fun t => (E t).finsetCells) := Finset.sdiff_disjoint
      exact hd.mono hU (Finset.subset_biUnion_of_mem (fun t => (E t).finsetCells) hq)
    | inr p =>
      by_cases he : p.1.val = q
      · subst q
        exact hLocal p
      · have hU := (hFoot (.inr p)).trans (hCollar p)
        exact outside (hU.trans (hE p.1.val p.1.property).finsetCells_subset)
          ((hApart p.1.property hq he).mono_left hU)
  have hEmpty : extrudedRegion movie start height (∅ : Finset (Site 3)) = ∅ := by
    ext u
    simp [mem_extrudedRegion]
  refine ⟨_, S, ?_, hPortsSep, ?_, ?_, ?_⟩
  · intro p j hj
    rw [(hRead p).1]
    exact (hShape (e p)).2.2.2.2.2 j (fun he => hj (he.trans (hRead p).2.symm))
  · intro p q hq
    change (projectedLatticeBox (S.box p) movie).SeparatedBy (F q) space
    rw [(hRead p).1]
    exact hClear (e p) q hq
  · simpa only [hEmpty, Finset.empty_union, body] using hInside
  · simpa only [hEmpty, Finset.empty_union, body] using hPos

theorem TwoAxisCondition.exists_guardedStationaryColumnExports_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (floor : ℕ) (guard : ℤ) (hGuard : 0 ≤ guard) :
    ∃ C heightFloor primitiveWidth : ℕ, ∃ radius : ℤ,
      0 < C ∧ floor ≤ C ∧ 0 < radius ∧
      ∀ {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3) (F E : ι → HalfOpenLatticeBox 3)
        (movie : Fin 4) (start : ℤ) (height bound : ℕ) (space : ℤ),
      heightFloor ≤ height →
      (∀ p ∈ I, (F p).IsNestedIn (E p)) → (∀ p ∈ I, (E p).IsNestedIn B) →
      (∀ p ∈ I, ∀ j, (E p).lower j < (E p).upper j) →
      ((I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells) →
      (∀ p ∈ I, ∀ Q : HalfOpenLatticeBox 3, Q.IsNestedIn B → (∀ j, Q.lower j < Q.upper j) →
        Q.SeparatedBy (E p) 0 → Q.SeparatedBy (F p) space) →
      let core := B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)
      let body := extrudedRegion movie start height (B.finsetCells \ I.biUnion (fun p => (F p).finsetCells))
      ∀ (cover : AuxiliaryBasePrimitiveCover M primitiveWidth bound core),
      (∀ p : ↥I, CapCollarPrimitives P M movie start height radius space (E p.val) (F p.val)) →
      ∃ U : Finset (Site 4), ∃ S : LiteralMoviePorts M movie (start + (height : ℤ))
          (C + (M : ℕ)) (bound + 6 * I.card) true U,
        (∀ p j, j ≠ S.normal p → (C : ℤ) ≤ (S.box p).upper j - (S.box p).lower j ∧
          (S.box p).upper j - (S.box p).lower j < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun p q => (S.footprint p).SeparatedBy (S.footprint q) guard) ∧
        (∀ p q, q ∈ I → (S.footprint p).SeparatedBy (F q) space) ∧
        U ⊆ body ∧ FiniteRegionTiling P (body \ U) := by
  obtain ⟨C, hC, hFloor, build⟩ := hP.exists_guardedStationaryColumnExports_widthFirst_four M hM floor
  obtain ⟨heightFloor, primitiveWidth, radius, hRadius, build⟩ := build guard hGuard
  exact ⟨C, heightFloor, primitiveWidth, radius, hC, hFloor, hRadius, build⟩

end ContinuousRectangleTilings
