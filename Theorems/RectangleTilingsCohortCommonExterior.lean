import Theorems.RectangleTilingsNetworkExteriorDetours
import Theorems.RectangleTilingsRoutedPhysicalFiller
import Theorems.RectangleTilingsDisjointCohortConversion
import Theorems.RectangleTilingsLongHoleExport

/-! The exact common exterior of literal boxes with a fat endpoint grid. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open HalfOpenLatticeBox

variable {ι : Type*}

/-- Each collar contains the exposed neighbours of one node and stays out
of the reserved nodes. This remains true after removing any other nodes. -/
theorem regionPathConnected_remove_nodes_with_collars {A κ : Type*} {adj : A → A → Prop}
    (hsymm : Symmetric adj) {ambient : Set A} (S : Finset κ)
    (node collar : κ → Set A) (hamb : RegionPathConnected adj ambient)
    (hPath : ∀ t ∈ S, RegionPathConnected adj (collar t))
    (hNE : ∀ t ∈ S, (collar t).Nonempty)
    (hSafe : ∀ t ∈ S, collar t ⊆ ambient \ {u | ∃ s ∈ S, u ∈ node s})
    (hFront : ∀ t ∈ S, ∀ ⦃u v⦄, u ∈ ambient \ node t → v ∈ ambient →
      v ∈ node t → adj u v → u ∈ collar t) :
    RegionPathConnected adj (ambient \ {u | ∃ t ∈ S, u ∈ node t}) := by
  classical
  have pass (J : Finset κ) (hJS : J ⊆ S) :
      RegionPathConnected adj (ambient \ {u | ∃ t ∈ J, u ∈ node t}) := by
    induction J using Finset.induction_on with
    | empty => simpa using hamb
    | @insert t J ht ih =>
      have hS : t ∈ S := hJS (Finset.mem_insert_self t J)
      have hJ : J ⊆ S := fun _ hu => hJS (Finset.mem_insert_of_mem hu)
      have hEq : ambient \ {u | ∃ t' ∈ insert t J, u ∈ node t'} =
          (ambient \ {u | ∃ t' ∈ J, u ∈ node t'}) \ node t := by
        ext u
        simp only [Set.mem_diff, Set.mem_setOf_eq, Finset.mem_insert]
        constructor
        · rintro ⟨ha, hn⟩
          exact ⟨⟨ha, fun ⟨s, hs, hu⟩ => hn ⟨s, Or.inr hs, hu⟩⟩,
            fun hu => hn ⟨t, Or.inl rfl, hu⟩⟩
        · rintro ⟨⟨ha, hn⟩, h⟩
          refine ⟨ha, ?_⟩
          rintro ⟨s, rfl | hs, hu⟩
          · exact h hu
          · exact hn ⟨s, hs, hu⟩
      rw [hEq]
      apply regionPathConnected_sdiff_of_collar hsymm (ih hJ) (hPath t hS) (hNE t hS)
      · intro u hu
        obtain ⟨ha, hs⟩ := hSafe t hS hu
        exact ⟨⟨ha, fun ⟨s, h, hu'⟩ => hs ⟨s, hJ h, hu'⟩⟩, fun hu' => hs ⟨t, hS, hu'⟩⟩
      · intro u v hu hv hn huv
        exact hFront t hS ⟨hu.1.1, hu.2⟩ hv.1 hn huv
  exact pass S (Finset.Subset.refl _)

/-- Remove all local nodes first and then the literal cores of all protected
tubes. Even when the tube network has cycles, the exposed ends were already
removed and its lateral detours remain available. -/
theorem commonExterior_connected_of_node_and_tube_collars {N E : Type*}
    (ambient : HalfOpenLatticeBox 3) (S : Finset N) (R : Finset E)
    (node collar : N → Set (Site 3)) (outer core : E → HalfOpenLatticeBox 3)
    (axis : E → Fin 3) (g : E → ℤ)
    (hPath : ∀ t ∈ S, RegionPathConnected WireGridAdjacent (collar t))
    (hNE : ∀ t ∈ S, (collar t).Nonempty)
    (hSafe : ∀ t ∈ S, collar t ⊆ ambient.cells \ {u | ∃ s ∈ S, u ∈ node s})
    (hFront : ∀ t ∈ S, ∀ ⦃u v⦄, u ∈ ambient.cells \ node t → v ∈ ambient.cells →
      v ∈ node t → WireGridAdjacent u v → u ∈ collar t)
    (G : ∀ e ∈ R, StraightCorridorShell (outer e) (core e) (axis e) (g e))
    (hg : ∀ e ∈ R, 0 < g e)
    (hLateral : ∀ e ∈ R, (outer e).cells \ (core e).cells ⊆ ambient.cells \ {u | ∃ s ∈ S, u ∈ node s})
    (hEnd : ∀ e ∈ R, Disjoint (ambient.cells \ {u | ∃ s ∈ S, u ∈ node s})
      (StraightCorridorShell.endSites (outer e) (core e) (axis e)))
    (hSeparation : ∀ e ∈ R, ∀ f ∈ R, e ≠ f →
      Disjoint ((outer e).cells \ (core e).cells) (core f).cells) :
    RegionPathConnected WireGridAdjacent
      (ambient.cells \ ({u | ∃ s ∈ S, u ∈ node s} ∪ {u | ∃ e ∈ R, u ∈ (core e).cells})) := by
  have hn := regionPathConnected_remove_nodes_with_collars (fun _ _ h => h.symm) S node collar
    ambient.facePathConnected hPath hNE hSafe hFront
  have ht := StraightCorridorShell.ambient_sdiff_finite_cores_connected R outer core axis g G hg hn
    hLateral hEnd hSeparation
  have he : (ambient.cells \ {u | ∃ s ∈ S, u ∈ node s}) \ {u | ∃ e ∈ R, u ∈ (core e).cells} =
      ambient.cells \ ({u | ∃ s ∈ S, u ∈ node s} ∪ {u | ∃ e ∈ R, u ∈ (core e).cells}) := by
    ext u
    simp only [Set.mem_diff, Set.mem_union]
    tauto
  rwa [he] at ht

private theorem eq_gridInterval_of_common_value {A B : HalfOpenLatticeBox 3}
    {levels : Fin 3 → Finset ℤ} (hA : A.IsGridCell levels) (hB : B.IsGridCell levels)
    (j : Fin 3) (x : ℤ) (hx : A.lower j ≤ x ∧ x < A.upper j)
    (hy : B.lower j ≤ x ∧ x < B.upper j) :
    A.lower j = B.lower j ∧ A.upper j = B.upper j := by
  have hlo := hA.level_outside (hB j).1
  have hlo' := hB.level_outside (hA j).1
  have hhi := hA.level_outside (hB j).2.1
  have hhi' := hB.level_outside (hA j).2.1
  omega

private theorem gridCells_faceContact_of_step {A B : HalfOpenLatticeBox 3}
    {levels : Fin 3 → Finset ℤ} {fat : ℤ} (hA : A.IsGridCell levels) (hB : B.IsGridCell levels)
    (hFat : ∀ j, fat ≤ A.upper j - A.lower j)
    {x y : Site 3} (hx : x ∈ A.cells) (hy : y ∈ B.cells) (hne : A ≠ B)
    (hxy : WireGridAdjacent x y) : FatRectangularFaceAdjacent fat A B := by
  obtain ⟨axis, step, ht⟩ := hxy
  have ht' (j : Fin 3) (hj : j ≠ axis) : A.lower j = B.lower j ∧ A.upper j = B.upper j :=
    eq_gridInterval_of_common_value hA hB j (x j) (hx j) (by rw [ht j hj]; exact hy j)
  have hAway (h : B.lower axis ≤ x axis ∧ x axis < B.upper axis) : False := by
    apply hne (hA.eq_of_common_site hB hx ?_)
    intro j
    by_cases hj : j = axis
    · simpa only [hj] using h
    · rw [ht j hj]
      exact hy j
  have hAway' (h : A.lower axis ≤ y axis ∧ y axis < A.upper axis) : False := by
    apply hne (hA.eq_of_common_site hB ?_ hy)
    intro j
    by_cases hj : j = axis
    · simpa only [hj] using h
    · rw [← ht j hj]
      exact hx j
  refine ⟨axis, ?_, fun j hj => ?_⟩
  · have hx' := hx axis
    have hy' := hy axis
    rcases step with step | step
    · have hA' : A.upper axis = y axis := by
        by_contra hn
        apply hAway'
        omega
      have hB' := hB.level_outside (hA axis).2.1
      exact Or.inl (by omega)
    · have hB' : B.upper axis = x axis := by
        by_contra hn
        apply hAway
        omega
      have hA' := hA.level_outside (hB axis).2.1
      exact Or.inr (by omega)
  · obtain ⟨hl, hu⟩ := ht' j hj
    rw [← hl, ← hu, min_self, max_self]
    exact hFat j

def cohortCommonExterior (ambient : HalfOpenLatticeBox 3) (S : Finset ι)
    (obstacle : ι → HalfOpenLatticeBox 3) : Finset (Site 3) :=
  ambient.finsetCells \ S.biUnion (fun j => (obstacle j).finsetCells)

private def exteriorGridBoxes (levels : Fin 3 → Finset ℤ) (ambient : HalfOpenLatticeBox 3)
    (S : Finset ι) (obstacle : ι → HalfOpenLatticeBox 3) : Finset (HalfOpenLatticeBox 3) := by
  classical
  exact (latticeGridBoxes levels).filter (fun C => C.lower ∈ cohortCommonExterior ambient S obstacle)

private theorem exterior_grid_partition (levels : Fin 3 → Finset ℤ) (ambient : HalfOpenLatticeBox 3)
    (S : Finset ι) (obstacle : ι → HalfOpenLatticeBox 3)
    (hAmbient : ∀ j, ambient.lower j ∈ levels j ∧ ambient.upper j ∈ levels j)
    (hObs : ∀ t ∈ S, ∀ j, (obstacle t).lower j ∈ levels j ∧ (obstacle t).upper j ∈ levels j) :
    let F := exteriorGridBoxes levels ambient S obstacle
    (∀ C ∈ F, C.finsetCells ⊆ cohortCommonExterior ambient S obstacle) ∧
    (∀ u ∈ cohortCommonExterior ambient S obstacle, ∃ C ∈ F, u ∈ C.cells) := by
  classical
  dsimp only
  have combo {C : HalfOpenLatticeBox 3} (hc : C.IsGridCell levels)
      {u v : Site 3} (hu : u ∈ C.cells) (hv : v ∈ C.cells) :
      u ∈ cohortCommonExterior ambient S obstacle ↔ v ∈ cohortCommonExterior ambient S obstacle := by
    have hEq (B : HalfOpenLatticeBox 3) (hB : ∀ j, B.lower j ∈ levels j ∧ B.upper j ∈ levels j) :
        u ∈ B.finsetCells ↔ v ∈ B.finsetCells := by
      rw [B.mem_finsetCells_iff, B.mem_finsetCells_iff]
      exact hc.mem_box_iff hB hu hv
    simp only [cohortCommonExterior, Finset.mem_sdiff, Finset.mem_biUnion, hEq ambient hAmbient]
    exact and_congr_right fun _ => not_congr (exists_congr fun t =>
      and_congr_right fun ht => hEq (obstacle t) (hObs t ht))
  constructor
  · intro C hC u hu
    have h := Finset.mem_filter.mp hC
    have hc := mem_latticeGridBoxes.mp h.1
    exact (combo hc (fun j => ⟨le_rfl, (hc j).2.2.1⟩) ((C.mem_finsetCells_iff u).mp hu)).mp h.2
  · intro u hu
    have hA := (ambient.mem_finsetCells_iff u).mp (Finset.mem_sdiff.mp hu).1
    obtain ⟨C, hc, huC⟩ := HalfOpenLatticeBox.exists_gridCell_containing levels u
      (fun j => ⟨ambient.lower j, (hAmbient j).1, (hA j).1⟩)
      (fun j => ⟨ambient.upper j, (hAmbient j).2, (hA j).2⟩)
    exact ⟨C, Finset.mem_filter.mpr ⟨mem_latticeGridBoxes.mpr hc,
      (combo hc huC (fun j => ⟨le_rfl, (hc j).2.2.1⟩)).mp hu⟩, huC⟩

/-- Turn any genuine site-level exterior connectivity proof into connected
fat face windows for the exact common grid partition. The cell count
depends on endpoint count, with no bound on the distances between cuts. -/
theorem exists_fatCohortCommonExterior_grid_with_grid (levels : Fin 3 → Finset ℤ)
    (ambient : HalfOpenLatticeBox 3) (S : Finset ι) (obstacle : ι → HalfOpenLatticeBox 3)
    (N fat : ℕ) (hN : ∀ j, (levels j).card ≤ N)
    (hAmbient : ∀ j, ambient.lower j ∈ levels j ∧ ambient.upper j ∈ levels j)
    (hObs : ∀ t ∈ S, ∀ j, (obstacle t).lower j ∈ levels j ∧ (obstacle t).upper j ∈ levels j)
    (hGap : ∀ j a b, a ∈ levels j → b ∈ levels j → a < b → (fat : ℤ) ≤ b - a)
    (hConn : RegionPathConnected WireGridAdjacent (cohortCommonExterior ambient S obstacle : Set (Site 3)))
    (hNE : (cohortCommonExterior ambient S obstacle).Nonempty) :
    ∃ (m : ℕ) (cell : Fin m → HalfOpenLatticeBox 3) (root : Fin m),
      m ≤ (N * N) ^ 3 ∧
      (Finset.univ.biUnion fun v => (cell v).finsetCells) = cohortCommonExterior ambient S obstacle ∧
      (Pairwise fun v w => Disjoint (cell v).cells (cell w).cells) ∧
      (∀ v j, (fat : ℤ) ≤ (cell v).upper j - (cell v).lower j) ∧
      (∀ v, (cell v).IsGridCell levels) ∧
      (∀ v, Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent fat (cell u) (cell v)) root v) := by
  classical
  let U := cohortCommonExterior ambient S obstacle
  let F := exteriorGridBoxes levels ambient S obstacle
  have hC (C : ↥F) : C.val.IsGridCell levels :=
    mem_latticeGridBoxes.mp (Finset.mem_filter.mp C.property).1
  have hFat (C : ↥F) (j : Fin 3) : (fat : ℤ) ≤ C.val.upper j - C.val.lower j :=
    hGap j _ _ (hC C j).1 (hC C j).2.1 (hC C j).2.2.1
  have hLower (C : ↥F) : C.val.lower ∈ C.val.cells :=
    fun j => ⟨le_rfl, (hC C j).2.2.1⟩
  obtain ⟨hSub, hCover⟩ := exterior_grid_partition levels ambient S obstacle hAmbient hObs
  obtain ⟨u₀, hu₀⟩ := hNE
  obtain ⟨C₀, hC₀, _⟩ := hCover u₀ hu₀
  let root : ↥F := ⟨C₀, hC₀⟩
  have hChoice (u : Site 3) (hu : u ∈ U) : ∃ C : ↥F, u ∈ C.val.cells := by
    obtain ⟨C, hC', hu⟩ := hCover u hu
    exact ⟨⟨C, hC'⟩, hu⟩
  let owner (u : Site 3) : ↥F := if hu : u ∈ U then Classical.choose (hChoice u hu) else root
  have hOwn (u : Site 3) (hu : u ∈ U) : u ∈ (owner u).val.cells := by
    simpa only [owner, dif_pos hu] using Classical.choose_spec (hChoice u hu)
  have hOwner (C : ↥F) : owner C.val.lower = C := by
    have h := hSub C.val C.property ((C.val.mem_finsetCells_iff _).mpr (hLower C))
    exact Subtype.ext ((hC (owner C.val.lower)).eq_of_common_site (hC C) (hOwn _ h) (hLower C))
  let adj (C D : ↥F) := FatRectangularFaceAdjacent fat C.val D.val
  have lift {x y : Site 3} (p : RegionPath WireGridAdjacent (U : Set (Site 3)) x y) :
      Relation.ReflTransGen adj (owner x) (owner y) := by
    induction p with
    | refl => exact .refl
    | @tail x y _ hp ih =>
      have hx := hOwn x hp.1
      have hy := hOwn y hp.2.1
      by_cases he : owner x = owner y
      · exact he ▸ ih
      · exact ih.tail (gridCells_faceContact_of_step (hC (owner x)) (hC (owner y))
          (hFat (owner x)) hx hy (fun hv => he (Subtype.ext hv)) hp.2.2)
  have hPath (C : ↥F) : Relation.ReflTransGen adj root C := by
    have h := lift (hConn (hSub root.val root.property ((root.val.mem_finsetCells_iff _).mpr (hLower root)))
      (hSub C.val C.property ((C.val.mem_finsetCells_iff _).mpr (hLower C))))
    simpa only [hOwner root, hOwner C] using h
  let e := (Fintype.equivFin ↥F).symm
  let cell (v : Fin (Fintype.card ↥F)) := (e v).val
  have hCount : F.card ≤ (N * N) ^ 3 :=
    (Finset.card_filter_le _ _).trans (latticeGridBoxes_card_le levels N hN)
  refine ⟨Fintype.card ↥F, cell, e.symm root, by simpa only [Fintype.card_coe] using hCount,
    ?_, ?_, fun v => hFat (e v), fun v => hC (e v), ?_⟩
  · ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv⟩
      exact hSub _ (e v).property hv
    · intro hu
      obtain ⟨C, hC', hu'⟩ := hCover u hu
      refine ⟨e.symm ⟨C, hC'⟩, ?_⟩
      simpa only [cell, Equiv.apply_symm_apply] using (C.mem_finsetCells_iff _).mpr hu'
  · intro v w hne
    apply Set.disjoint_left.mpr
    intro u hu hv
    exact hne (e.injective (Subtype.ext ((hC _).eq_of_common_site (hC _) hu hv)))
  · intro v
    have hn : Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent fat (cell u) (cell v))
        (e.symm root) (e.symm (e v)) :=
      Relation.ReflTransGen.lift e.symm (fun u v huv => by
        simpa only [cell, Equiv.apply_symm_apply] using huv) (hPath (e v))
    simpa only [Equiv.symm_apply_apply] using hn

/-- Compatibility wrapper retaining the original public statement. -/
theorem exists_fatCohortCommonExterior_grid (levels : Fin 3 → Finset ℤ)
    (ambient : HalfOpenLatticeBox 3) (S : Finset ι) (obstacle : ι → HalfOpenLatticeBox 3)
    (N fat : ℕ) (hN : ∀ j, (levels j).card ≤ N)
    (hAmbient : ∀ j, ambient.lower j ∈ levels j ∧ ambient.upper j ∈ levels j)
    (hObs : ∀ t ∈ S, ∀ j, (obstacle t).lower j ∈ levels j ∧ (obstacle t).upper j ∈ levels j)
    (hGap : ∀ j a b, a ∈ levels j → b ∈ levels j → a < b → (fat : ℤ) ≤ b - a)
    (hConn : RegionPathConnected WireGridAdjacent (cohortCommonExterior ambient S obstacle : Set (Site 3)))
    (hNE : (cohortCommonExterior ambient S obstacle).Nonempty) :
    ∃ (m : ℕ) (cell : Fin m → HalfOpenLatticeBox 3) (root : Fin m),
      m ≤ (N * N) ^ 3 ∧
      (Finset.univ.biUnion fun v => (cell v).finsetCells) = cohortCommonExterior ambient S obstacle ∧
      (Pairwise fun v w => Disjoint (cell v).cells (cell w).cells) ∧
      (∀ v j, (fat : ℤ) ≤ (cell v).upper j - (cell v).lower j) ∧
      (∀ v, Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent fat (cell u) (cell v)) root v) := by
  obtain ⟨m, cell, root, hCount, hCover, hDisj, hWidth, _, hPath⟩ :=
    exists_fatCohortCommonExterior_grid_with_grid levels ambient S obstacle N fat hN hAmbient hObs hGap hConn hNE
  exact ⟨m, cell, root, hCount, hCover, hDisj, hWidth, hPath⟩

/-- A connected exact common exterior with fat endpoint separation is
positively filled by projected originals. The filling thresholds are
chosen from the endpoint count before any endpoint positions. -/
theorem TwoAxisCondition.exists_positiveCohortCommonExterior_of_endpointGrid_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) (N : ℕ) :
    ∃ fat : ℕ, 0 < fat ∧
      ∀ {ι : Type} (levels : Fin 3 → Finset ℤ) (ambient : HalfOpenLatticeBox 3)
        (S : Finset ι) (obstacle : ι → HalfOpenLatticeBox 3),
      (∀ j, (levels j).card ≤ N) →
      (∀ j, ambient.lower j ∈ levels j ∧ ambient.upper j ∈ levels j) →
      (∀ t ∈ S, ∀ j, (obstacle t).lower j ∈ levels j ∧ (obstacle t).upper j ∈ levels j) →
      (∀ j a b, a ∈ levels j → b ∈ levels j → a < b → (fat : ℤ) ≤ b - a) →
      RegionPathConnected WireGridAdjacent (cohortCommonExterior ambient S obstacle : Set (Site 3)) →
      finiteRegionCharge P (cohortCommonExterior ambient S obstacle) = 0 →
      FiniteRegionTiling P (cohortCommonExterior ambient S obstacle) := by
  classical
  obtain ⟨D, _, fill⟩ := hP.exists_routedFatComplex_physicalHole_fill_three
  obtain ⟨M₀, hM₀, hSides⟩ := exists_pos_common_side_multiple P
  let M : ℕ+ := ⟨M₀ * (D + 1), Nat.mul_pos hM₀ (Nat.succ_pos _)⟩
  have hDM : D ≤ (M : ℕ) := by
    have h := Nat.mul_le_mul_right (D + 1) hM₀
    simp only [Nat.one_mul] at h
    change D ≤ M₀ * (D + 1)
    omega
  have hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ) :=
    fun R hR j => (hSides R hR j).trans (dvd_mul_right M₀ (D + 1))
  obtain ⟨minimum, a, _, _, _, fill⟩ := fill M hM hDM
  obtain ⟨K, gap, room, fill⟩ := fill ((N * N) ^ 3) 0 0 (boxChargeCatalogueThree P M)
  let depth := a * M + gap
  let span := 2 * gap + K * (a * M + M + gap)
  let fat := room + 2 * depth + span + 1
  refine ⟨fat, by dsimp [fat]; omega, ?_⟩
  intro ι levels ambient S obstacle hN hAmbient hObs hGap hConn hZero
  by_cases hNE : (cohortCommonExterior ambient S obstacle).Nonempty
  · obtain ⟨n, cell, root, hCount, hCover, hDisj, hWide, hPath⟩ :=
      exists_fatCohortCommonExterior_grid levels ambient S obstacle N fat hN hAmbient hObs hGap hConn hNE
    let adj (v w : Fin n) := FatRectangularFaceAdjacent fat (cell v) (cell w)
    let old (_ : Fin n) : Finset Unit := ∅
    let hole (_ : Fin n) (_ : Unit) := ambient
    have hDepth : (depth : ℤ) ≤ fat := by dsimp [fat]; omega
    have hSpan : (span : ℤ) ≤ (fat : ℤ) - 2 * (depth : ℤ) := by
      dsimp only [fat]
      push_cast
      omega
    have make (u v : Fin n) (h : adj u v) :=
      exists_orientedFatFaceFrame_of_contact cell depth fat h
        (fun j => ⟨hDepth.trans (hWide u j), hDepth.trans (hWide v j)⟩)
    let F (u v : Fin n) (_ : u < v) (h : adj u v) := Classical.choose (make u v h)
    have hFrame (u v : Fin n) (huv : u < v) (h : adj u v) (j : Fin 3)
        (hj : j ≠ (F u v huv h).frame.axis) :
        2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤
          (F u v huv h).frame.box.upper j - (F u v huv h).frame.box.lower j := by
      have hS : 2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) = (span : ℤ) := by
        simp [span, Nat.cast_add, Nat.cast_mul]
      rw [hS]
      exact hSpan.trans (Classical.choose_spec (make u v h) j hj)
    have hRoom : (room : ℤ) ≤ fat := by dsimp [fat]; omega
    have hC (v : Fin n) : finiteRegionCharge P ((cell v).finsetCells \ (old v).biUnion
        (fun p => (hole v p).finsetCells)) ∈ boxChargeCatalogueThree P M := by
      simpa [old] using hP.latticeBoxCharge_mem_catalogue_three M M.pos hM (cell v)
    have hZ : finiteRegionCharge P (Finset.univ.biUnion (fun v =>
      (cell v).finsetCells \ (old v).biUnion (fun p => (hole v p).finsetCells))) = 0 := by
      simpa [old, hCover] using hZero
    have hFill := fill cell old hole (by simpa only [Fintype.card_fin] using hCount)
      hDisj (fun v j => hRoom.trans (hWide v j)) (by simp [old]) (by simp [old])
      (by simp [old]) (by simp [old]) (by simp [old]) adj root
      (fun _ _ h => fatRectangularFaceAdjacent_symm fat h) hPath hC hZ F hFrame (by simp [old])
    simpa [old, hCover] using hFill
  · rw [Finset.not_nonempty_iff_eq_empty.mp hNE]
    exact FiniteRegionTiling.empty P

/-- Positively assemble literal cohorts at independent cuts, a stationary
protected inventory, and the common exterior in the original ambient.
The exterior tiling is constructed from the projected charge equation. -/
theorem TwoAxisCondition.exists_cohortStage_of_endpointGrid_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (i : Fin 4) (N : ℕ) :
    ∃ fat : ℕ, 0 < fat ∧
      ∀ {ι κ : Type} (levels : Fin 3 → Finset ℤ) (ambient : HalfOpenLatticeBox 3)
        (S : Finset ι) (obstacle : ι → HalfOpenLatticeBox 3) (C : Finset κ)
        (arena input output : κ → Finset (Site 3)) (parked : Finset (Site 3))
        (cut : κ → ℤ) (exports : κ → Finset (Site 4)) (start : ℤ) (height : ℕ),
      (∀ j, (levels j).card ≤ N) →
      (∀ j, ambient.lower j ∈ levels j ∧ ambient.upper j ∈ levels j) →
      (∀ t ∈ S, ∀ j, (obstacle t).lower j ∈ levels j ∧ (obstacle t).upper j ∈ levels j) →
      (∀ j a b, a ∈ levels j → b ∈ levels j → a < b → (fat : ℤ) ≤ b - a) →
      S.biUnion (fun t => (obstacle t).finsetCells) = parked ∪ C.biUnion arena →
      RegionPathConnected WireGridAdjacent (cohortCommonExterior ambient S obstacle : Set (Site 3)) →
      parked ⊆ ambient.finsetCells → (∀ t ∈ C, arena t ⊆ ambient.finsetCells \ parked) →
      (C : Set κ).PairwiseDisjoint arena →
      finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P i) ambient.finsetCells =
        finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P i) parked →
      (∀ t ∈ C, finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P i) (arena t) = 0) →
      (∀ t ∈ C, input t ⊆ arena t) →
      (∀ t ∈ C, output t ⊆ arena t) →
      (∀ t ∈ C, start ≤ cut t ∧ cut t ≤ start + (height : ℤ)) →
      (∀ t ∈ C, exports t ⊆ extrudedRegion i start height (arena t)) →
      (∀ R ∈ P, (R i : ℕ) ∣ height) →
      let holes (t : κ) := (literalPrefixRegion i start (cut t) (input t) ∪
        literalTailRegion i (cut t) (start + (height : ℤ)) (output t)) ∪ exports t
      (∀ t ∈ C, FiniteRegionTiling P (extrudedRegion i start height (arena t) \ holes t)) →
      FiniteRegionTiling P (extrudedRegion i start height ambient.finsetCells \
        (extrudedRegion i start height parked ∪ C.biUnion holes)) := by
  let Q := ContinuousRectangleTilings.deleteAxisPalette P i
  obtain ⟨fat, hfat, fill⟩ := (hP.deleteAxisPalette i).exists_positiveCohortCommonExterior_of_endpointGrid_three N
  refine ⟨fat, hfat, ?_⟩
  intro ι κ levels ambient S obstacle C arena input output parked cut exports start height hN hEnd hObs hGap
    hRep hConn hPark hArena hDisj hAmbientCharge hCharge hIn hOut hCut hExport hPeriod holes hLocal
  let B := ambient.finsetCells \ parked
  let A := C.biUnion arena
  have hA : A ⊆ B := by
    intro u hu
    obtain ⟨t, ht, hv⟩ := Finset.mem_biUnion.mp hu
    exact hArena t ht hv
  have hACharge : finiteRegionCharge Q A = 0 := by
    unfold A finiteRegionCharge
    rw [Finset.sum_biUnion hDisj]
    apply Finset.sum_eq_zero
    exact hCharge
  have hBCharge : finiteRegionCharge Q B = 0 := by
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hPark, hAmbientCharge, sub_self]
  have hQ : finiteRegionCharge Q (B \ A) = 0 := by
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hA, hACharge, hBCharge, sub_zero]
  have hExact : cohortCommonExterior ambient S obstacle = B \ A := by
    unfold cohortCommonExterior
    rw [hRep]
    ext u
    simp only [B, A, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hOuter : FiniteRegionTiling Q (B \ A) := by
    rw [← hExact]
    exact fill levels ambient S obstacle hN hEnd hObs hGap hConn (hExact.symm ▸ hQ)
  have hTile := literalCohortConverters_assemble i start height C B arena input output cut exports
    hArena hDisj hIn hOut hCut hExport hPeriod hOuter hLocal
  change FiniteRegionTiling P (extrudedRegion i start height (ambient.finsetCells \ parked) \ C.biUnion holes)
    at hTile
  rw [extrudedRegion_sdiff_set] at hTile
  convert hTile using 1
  ext u
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

end ContinuousRectangleTilings
