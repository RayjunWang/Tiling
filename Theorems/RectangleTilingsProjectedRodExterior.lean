import Theorems.RectangleTilingsCohortCommonExterior
import Theorems.RectangleTilingsLatticeShellConnectivity

/-!
# Connected literal exteriors of separated rods with clipped contacts

Each obstacle has two nonspanning coordinates. Its one-cell collar is
clipped at actual ambient contacts, is connected by literal annular paths,
captures every exposed unit neighbour, and avoids all other obstacles.
No bound on the remaining coordinate is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedRodExterior

open TerminalEscapes

def collarOuter (B R : HalfOpenLatticeBox 3) : HalfOpenLatticeBox 3 :=
  ⟨fun j => max (B.lower j) (R.lower j - 1), fun j => min (B.upper j) (R.upper j + 1)⟩

def NonspanningTwo (B R : HalfOpenLatticeBox 3) : Prop :=
  ∃ j k : Fin 3, j ≠ k ∧
    (B.lower j < R.lower j ∨ R.upper j < B.upper j) ∧
    (B.lower k < R.lower k ∨ R.upper k < B.upper k)

theorem nested_collar (B R : HalfOpenLatticeBox 3) (h : R.IsNestedIn B) :
    R.IsNestedIn (collarOuter B R) ∧ (collarOuter B R).IsNestedIn B := by
  have hLow (j : Fin 3) : (collarOuter B R).lower j ≤ R.lower j :=
    max_le (h j).1 (by omega)
  have hHigh (j : Fin 3) : R.upper j ≤ (collarOuter B R).upper j :=
    le_min (h j).2.2 (by omega)
  refine ⟨fun j => ⟨hLow j, (h j).2.1, hHigh j⟩, fun j => ?_⟩
  exact ⟨le_max_left _ _, (hLow j).trans ((h j).2.1.trans (hHigh j)), min_le_left _ _⟩

theorem collar_gap (B R : HalfOpenLatticeBox 3) (j : Fin 3)
    (h : B.lower j < R.lower j ∨ R.upper j < B.upper j) :
    ∃ side : Bool, (annularGridInterval (collarOuter B R) R j (some side)).1 <
      (annularGridInterval (collarOuter B R) R j (some side)).2 := by
  rcases h with h | h
  · refine ⟨false, ?_⟩
    change max (B.lower j) (R.lower j - 1) < R.lower j
    exact max_lt h (by omega)
  · refine ⟨true, ?_⟩
    change R.upper j < min (B.upper j) (R.upper j + 1)
    exact lt_min h (by omega)

theorem collar_nonempty (B R : HalfOpenLatticeBox 3) (hNest : R.IsNestedIn B)
    (hPos : ∀ j, R.lower j < R.upper j) (hGap : NonspanningTwo B R) :
    ((collarOuter B R).cells \ R.cells).Nonempty := by
  obtain ⟨j, _, _, hJ, _⟩ := hGap
  have hN := (nested_collar B R hNest).1
  rcases hJ with hJ | hJ
  · let u := Function.update R.lower j ((collarOuter B R).lower j)
    have hLower : (collarOuter B R).lower j < R.lower j := max_lt hJ (by omega)
    refine ⟨u, ?_, ?_⟩
    · intro k
      by_cases hk : k = j
      · subst k
        simp only [u, Function.update_self]
        exact ⟨le_rfl, hLower.trans ((hPos j).trans_le (hN j).2.2)⟩
      · simp only [u, Function.update_of_ne hk]
        exact ⟨(hN k).1, (hPos k).trans_le (hN k).2.2⟩
    · intro hu
      have hh := (hu j).1
      simp only [u, Function.update_self] at hh
      omega
  · let u := Function.update R.lower j (R.upper j)
    have hUpper : R.upper j < (collarOuter B R).upper j := lt_min hJ (by omega)
    refine ⟨u, ?_, ?_⟩
    · intro k
      by_cases hk : k = j
      · subst k
        simp only [u, Function.update_self]
        exact ⟨(hN j).1.trans (hPos j).le, hUpper⟩
      · simp only [u, Function.update_of_ne hk]
        exact ⟨(hN k).1, (hPos k).trans_le (hN k).2.2⟩
    · intro hu
      have hh := (hu j).2
      simp only [u, Function.update_self] at hh
      omega

theorem collar_connected (B R : HalfOpenLatticeBox 3) (hNest : R.IsNestedIn B)
    (hPos : ∀ j, R.lower j < R.upper j) (hGap : NonspanningTwo B R) :
    RegionPathConnected WireGridAdjacent ((collarOuter B R).cells \ R.cells) := by
  obtain ⟨j, k, hjk, hJ, hK⟩ := hGap
  obtain ⟨sj, hsJ⟩ := collar_gap B R j hJ
  obtain ⟨sk, hsK⟩ := collar_gap B R k hK
  intro u v hu hv
  have hu' : u ∈ (collarOuter B R).finsetCells \ R.finsetCells :=
    Finset.mem_sdiff.mpr ⟨((collarOuter B R).mem_finsetCells_iff _).mpr hu.1,
      fun h => hu.2 ((R.mem_finsetCells_iff _).mp h)⟩
  have hv' : v ∈ (collarOuter B R).finsetCells \ R.finsetCells :=
    Finset.mem_sdiff.mpr ⟨((collarOuter B R).mem_finsetCells_iff _).mpr hv.1,
      fun h => hv.2 ((R.mem_finsetCells_iff _).mp h)⟩
  have hp := shell_unit_connected (collarOuter B R) R (nested_collar B R hNest).1
    hPos j k hjk sj sk hsJ hsK u v hu' hv'
  apply Relation.ReflTransGen.mono ?_ hp
  intro x z h
  obtain ⟨axis, hs, he⟩ := h.2.2
  have hx := Finset.mem_sdiff.mp h.1
  have hz := Finset.mem_sdiff.mp h.2.1
  exact ⟨⟨((collarOuter B R).mem_finsetCells_iff _).mp hx.1,
      fun hr => hx.2 ((R.mem_finsetCells_iff _).mpr hr)⟩,
    ⟨((collarOuter B R).mem_finsetCells_iff _).mp hz.1,
      fun hr => hz.2 ((R.mem_finsetCells_iff _).mpr hr)⟩,
    axis, hs.imp Eq.symm Eq.symm, he⟩

/-- Exact exterior connectivity for finitely many separated literal rods
or boxes, including contacts with different ambient faces and corners.
Only two nonspanning coordinates per obstacle are needed. -/
theorem connected_exterior {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3)
    (R : ι → HalfOpenLatticeBox 3)
    (hNest : ∀ i ∈ I, (R i).IsNestedIn B)
    (hPos : ∀ i ∈ I, ∀ j, (R i).lower j < (R i).upper j)
    (hGap : ∀ i ∈ I, NonspanningTwo B (R i))
    (hSep : (I : Set ι).Pairwise fun i j => (R i).SeparatedBy (R j) 1) :
    RegionPathConnected WireGridAdjacent (cohortCommonExterior B I R : Set (Site 3)) := by
  classical
  let collar (i : ι) := (collarOuter B (R i)).cells \ (R i).cells
  have hSafe (i : ι) (hi : i ∈ I) : collar i ⊆ B.cells \ {u | ∃ j ∈ I, u ∈ (R j).cells} := by
    intro u hu
    have hEN := (nested_collar B (R i) (hNest i hi)).2
    refine ⟨fun axis => ⟨(hEN axis).1.trans (hu.1 axis).1,
      (hu.1 axis).2.trans_le (hEN axis).2.2⟩, ?_⟩
    rintro ⟨j, hj, huj⟩
    by_cases he : i = j
    · exact hu.2 (he ▸ huj)
    obtain ⟨axis, h | h⟩ := hSep hi hj he
    · have huE := hu.1 axis
      have huR := huj axis
      change _ ∧ u axis < min (B.upper axis) ((R i).upper axis + 1) at huE
      have hm := min_le_right (B.upper axis) ((R i).upper axis + 1)
      omega
    · have huE := hu.1 axis
      have huR := huj axis
      change max (B.lower axis) ((R i).lower axis - 1) ≤ u axis ∧ _ at huE
      have hm := le_max_right (B.lower axis) ((R i).lower axis - 1)
      omega
  have hFront (i : ι) (hi : i ∈ I) {u v : Site 3}
      (hu : u ∈ B.cells \ (R i).cells) (_hv : v ∈ B.cells)
      (hvR : v ∈ (R i).cells) (hUV : WireGridAdjacent u v) : u ∈ collar i := by
    refine ⟨?_, hu.2⟩
    obtain ⟨axis, hs, he⟩ := hUV
    intro j
    have huB := hu.1 j
    have hv := hvR j
    have hExpand : (R i).lower j - 1 ≤ u j ∧ u j < (R i).upper j + 1 := by
      by_cases hj : j = axis
      · subst j
        rcases hs with hs | hs <;> omega
      · rw [he j hj]
        omega
    exact ⟨max_le huB.1 hExpand.1, lt_min huB.2 hExpand.2⟩
  have hp := regionPathConnected_remove_nodes_with_collars (fun _ _ h => h.symm) I
    (fun i => (R i).cells) collar B.facePathConnected
    (fun i hi => collar_connected B (R i) (hNest i hi) (hPos i hi) (hGap i hi))
    (fun i hi => collar_nonempty B (R i) (hNest i hi) (hPos i hi) (hGap i hi)) hSafe hFront
  have hEq : (cohortCommonExterior B I R : Set (Site 3)) = B.cells \ {u | ∃ i ∈ I, u ∈ (R i).cells} := by
    ext u
    simp only [cohortCommonExterior, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_biUnion,
      HalfOpenLatticeBox.mem_finsetCells_iff, Set.mem_diff, Set.mem_setOf_eq]
  rwa [hEq]

/-- The actual separated-rod connectivity theorem supplies the missing
connectivity input to the exact fat endpoint-grid chart. -/
theorem exists_fat_chart {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3)
    (R : ι → HalfOpenLatticeBox 3)
    (hNest : ∀ i ∈ I, (R i).IsNestedIn B)
    (hPos : ∀ i ∈ I, ∀ j, (R i).lower j < (R i).upper j)
    (hNonspan : ∀ i ∈ I, NonspanningTwo B (R i))
    (hSep : (I : Set ι).Pairwise fun i j => (R i).SeparatedBy (R j) 1)
    (levels : Fin 3 → Finset ℤ) (N fat : ℕ) (hN : ∀ j, (levels j).card ≤ N)
    (hAmbient : ∀ j, B.lower j ∈ levels j ∧ B.upper j ∈ levels j)
    (hR : ∀ i ∈ I, ∀ j, (R i).lower j ∈ levels j ∧ (R i).upper j ∈ levels j)
    (hGap : ∀ j x y, x ∈ levels j → y ∈ levels j → x < y → (fat : ℤ) ≤ y - x)
    (hNE : (cohortCommonExterior B I R).Nonempty) :
    ∃ (n : ℕ) (cell : Fin n → HalfOpenLatticeBox 3) (root : Fin n),
      n ≤ (N * N) ^ 3 ∧
      Finset.univ.biUnion (fun v => (cell v).finsetCells) = cohortCommonExterior B I R ∧
      (Pairwise fun v w => Disjoint (cell v).cells (cell w).cells) ∧
      (∀ v j, (fat : ℤ) ≤ (cell v).upper j - (cell v).lower j) ∧
      ∀ v, Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent fat (cell u) (cell v)) root v :=
  exists_fatCohortCommonExterior_grid levels B I R N fat hN hAmbient hR hGap
    (connected_exterior I B R hNest hPos hNonspan hSep) hNE

end ContinuousRectangleTilings.ProjectedRodExterior

namespace ContinuousRectangleTilings

/-- Positive filling of the exact separated-rod exterior. Connectivity is
proved from the literal obstacles and their boundary contacts; only the
actual endpoint spacing and the charge equation remain as inputs. -/
theorem TwoAxisCondition.exists_positiveSeparatedRodExterior_of_endpointGrid_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) (N : ℕ) :
    ∃ fat : ℕ, 0 < fat ∧ ∀ {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3)
      (R : ι → HalfOpenLatticeBox 3) (levels : Fin 3 → Finset ℤ),
      (∀ i ∈ I, (R i).IsNestedIn B) →
      (∀ i ∈ I, ∀ j, (R i).lower j < (R i).upper j) →
      (∀ i ∈ I, ProjectedRodExterior.NonspanningTwo B (R i)) →
      ((I : Set ι).Pairwise fun i j => (R i).SeparatedBy (R j) 1) →
      (∀ j, (levels j).card ≤ N) →
      (∀ j, B.lower j ∈ levels j ∧ B.upper j ∈ levels j) →
      (∀ i ∈ I, ∀ j, (R i).lower j ∈ levels j ∧ (R i).upper j ∈ levels j) →
      (∀ j x y, x ∈ levels j → y ∈ levels j → x < y → (fat : ℤ) ≤ y - x) →
      finiteRegionCharge P (cohortCommonExterior B I R) = 0 →
      FiniteRegionTiling P (cohortCommonExterior B I R) := by
  obtain ⟨fat, hFat, hFill⟩ := hP.exists_positiveCohortCommonExterior_of_endpointGrid_three N
  refine ⟨fat, hFat, ?_⟩
  intro ι I B R levels hNest hPos hNonspan hSep hN hAmbient hR hGap hZero
  exact hFill levels B I R hN hAmbient hR hGap
    (ProjectedRodExterior.connected_exterior I B R hNest hPos hNonspan hSep) hZero

end ContinuousRectangleTilings
