import Theorems.RectangleTilingsInteriorBoxRemoval
import Theorems.RectangleTilingsLatticeShellConnectivity

/-! Literal box collars clipped at ambient walls. Two nonspanning
coordinates suffice, including simultaneous contacts at corners. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes

def clippedBoxCollarOuter {d : ℕ} (B R : HalfOpenLatticeBox d) : HalfOpenLatticeBox d :=
  ⟨fun j => max (B.lower j) (R.lower j - 1), fun j => min (B.upper j) (R.upper j + 1)⟩

def TwoNonspanningCoordinates {d : ℕ} (B R : HalfOpenLatticeBox d) : Prop :=
  ∃ j k : Fin d, j ≠ k ∧
    (B.lower j < R.lower j ∨ R.upper j < B.upper j) ∧
    (B.lower k < R.lower k ∨ R.upper k < B.upper k)

theorem clippedBoxCollar_nested {d : ℕ} (B R : HalfOpenLatticeBox d) (h : R.IsNestedIn B) :
    R.IsNestedIn (clippedBoxCollarOuter B R) ∧ (clippedBoxCollarOuter B R).IsNestedIn B := by
  have hL (j) : (clippedBoxCollarOuter B R).lower j ≤ R.lower j := max_le (h j).1 (by omega)
  have hU (j) : R.upper j ≤ (clippedBoxCollarOuter B R).upper j := le_min (h j).2.2 (by omega)
  exact ⟨fun j => ⟨hL j, (h j).2.1, hU j⟩,
    fun j => ⟨le_max_left _ _, (hL j).trans ((h j).2.1.trans (hU j)), min_le_left _ _⟩⟩

theorem clippedBoxCollar_nonempty {d : ℕ} (B R : HalfOpenLatticeBox d) (hNest : R.IsNestedIn B)
    (hPos : ∀ j, R.lower j < R.upper j) (hGap : TwoNonspanningCoordinates B R) :
    ((clippedBoxCollarOuter B R).cells \ R.cells).Nonempty := by
  obtain ⟨j, _, _, hJ, _⟩ := hGap
  have hN := (clippedBoxCollar_nested B R hNest).1
  rcases hJ with hJ | hJ
  · let u := Function.update R.lower j ((clippedBoxCollarOuter B R).lower j)
    have hLow : (clippedBoxCollarOuter B R).lower j < R.lower j := max_lt hJ (by omega)
    refine ⟨u, ?_, ?_⟩
    · intro k
      by_cases hk : k = j
      · subst k
        simp only [u, Function.update_self]
        exact ⟨le_rfl, hLow.trans ((hPos j).trans_le (hN j).2.2)⟩
      · simp only [u, Function.update_of_ne hk]
        exact ⟨(hN k).1, (hPos k).trans_le (hN k).2.2⟩
    · intro hu
      have hh := (hu j).1
      simp only [u, Function.update_self] at hh
      omega
  · let u := Function.update R.lower j (R.upper j)
    have hUp : R.upper j < (clippedBoxCollarOuter B R).upper j := lt_min hJ (by omega)
    refine ⟨u, ?_, ?_⟩
    · intro k
      by_cases hk : k = j
      · subst k
        simp only [u, Function.update_self]
        exact ⟨(hN j).1.trans (hPos j).le, hUp⟩
      · simp only [u, Function.update_of_ne hk]
        exact ⟨(hN k).1, (hPos k).trans_le (hN k).2.2⟩
    · intro hu
      have hh := (hu j).2
      simp only [u, Function.update_self] at hh
      omega

theorem clippedBoxCollar_connected {d : ℕ} (B R : HalfOpenLatticeBox d) (hNest : R.IsNestedIn B)
    (hPos : ∀ j, R.lower j < R.upper j) (hGap : TwoNonspanningCoordinates B R) :
    RegionPathConnected LatticeUnitAdjacent ((clippedBoxCollarOuter B R).cells \ R.cells) := by
  obtain ⟨j, k, hjk, hJ, hK⟩ := hGap
  have gap (t : Fin d) (ht : B.lower t < R.lower t ∨ R.upper t < B.upper t) :
      ∃ side : Bool, (annularGridInterval (clippedBoxCollarOuter B R) R t (some side)).1 <
        (annularGridInterval (clippedBoxCollarOuter B R) R t (some side)).2 := by
    rcases ht with ht | ht
    · refine ⟨false, ?_⟩
      change max (B.lower t) (R.lower t - 1) < R.lower t
      exact max_lt ht (by omega)
    · refine ⟨true, ?_⟩
      change R.upper t < min (B.upper t) (R.upper t + 1)
      exact lt_min ht (by omega)
  obtain ⟨sj, hsJ⟩ := gap j hJ
  obtain ⟨sk, hsK⟩ := gap k hK
  intro u v hu hv
  have convert {p : Site d} (hp : p ∈ (clippedBoxCollarOuter B R).cells \ R.cells) :
      p ∈ (clippedBoxCollarOuter B R).finsetCells \ R.finsetCells :=
    Finset.mem_sdiff.mpr ⟨((clippedBoxCollarOuter B R).mem_finsetCells_iff _).mpr hp.1,
      fun h => hp.2 ((R.mem_finsetCells_iff _).mp h)⟩
  have hp := shell_unit_connected (clippedBoxCollarOuter B R) R (clippedBoxCollar_nested B R hNest).1
    hPos j k hjk sj sk hsJ hsK u v (convert hu) (convert hv)
  apply Relation.ReflTransGen.mono ?_ hp
  intro x z h
  have hx := Finset.mem_sdiff.mp h.1
  have hz := Finset.mem_sdiff.mp h.2.1
  exact ⟨⟨((clippedBoxCollarOuter B R).mem_finsetCells_iff _).mp hx.1,
      fun hr => hx.2 ((R.mem_finsetCells_iff _).mpr hr)⟩,
    ⟨((clippedBoxCollarOuter B R).mem_finsetCells_iff _).mp hz.1,
      fun hr => hz.2 ((R.mem_finsetCells_iff _).mpr hr)⟩, h.2.2⟩

theorem remove_clipped_boxes_connected_nonempty {d : ℕ} {ι : Type}
    (B : HalfOpenLatticeBox d) (removed : Set (Site d)) (I : Finset ι) (Q : ι → HalfOpenLatticeBox d)
    (hConnected : RegionPathConnected LatticeUnitAdjacent (B.cells \ removed))
    (hNonempty : (B.cells \ removed).Nonempty)
    (hInside : ∀ i ∈ I, (Q i).IsNestedIn B)
    (hPositive : ∀ i ∈ I, ∀ j, (Q i).lower j < (Q i).upper j)
    (hNonspan : ∀ i ∈ I, TwoNonspanningCoordinates B (Q i))
    (hPair : (I : Set ι).Pairwise fun i j => (Q i).SeparatedBy (Q j) 1)
    (hAvoid : ∀ i ∈ I, Disjoint (clippedBoxCollarOuter B (Q i)).cells removed) :
    RegionPathConnected LatticeUnitAdjacent
      (B.cells \ (removed ∪ {u | ∃ i ∈ I, u ∈ (Q i).cells})) ∧
      (B.cells \ (removed ∪ {u | ∃ i ∈ I, u ∈ (Q i).cells})).Nonempty := by
  classical
  let U := B.cells \ removed
  let collar := fun i => (clippedBoxCollarOuter B (Q i)).cells \ (Q i).cells
  have hSafe (i : ι) (hi : i ∈ I) : collar i ⊆ U \ {u | ∃ j ∈ I, u ∈ (Q j).cells} := by
    intro u hu
    have hEN := (clippedBoxCollar_nested B (Q i) (hInside i hi)).2
    refine ⟨⟨fun j => ⟨(hEN j).1.trans (hu.1 j).1, (hu.1 j).2.trans_le (hEN j).2.2⟩,
      fun hw => Set.disjoint_left.mp (hAvoid i hi) hu.1 hw⟩, ?_⟩
    rintro ⟨j, hj, huj⟩
    by_cases he : i = j
    · exact hu.2 (he ▸ huj)
    obtain ⟨axis, h | h⟩ := hPair hi hj he
    · have huE := hu.1 axis
      have huR := huj axis
      change _ ∧ u axis < min (B.upper axis) ((Q i).upper axis + 1) at huE
      have hm := min_le_right (B.upper axis) ((Q i).upper axis + 1)
      omega
    · have huE := hu.1 axis
      have huR := huj axis
      change max (B.lower axis) ((Q i).lower axis - 1) ≤ u axis ∧ _ at huE
      have hm := le_max_right (B.lower axis) ((Q i).lower axis - 1)
      omega
  have hFront (i : ι) (_hi : i ∈ I) {u v : Site d}
      (hu : u ∈ U \ (Q i).cells) (_hv : v ∈ U)
      (hvR : v ∈ (Q i).cells) (hUV : LatticeUnitAdjacent u v) : u ∈ collar i := by
    refine ⟨?_, hu.2⟩
    obtain ⟨axis, hs, he⟩ := hUV
    intro j
    have huB := hu.1.1 j
    have hv := hvR j
    have hExpand : (Q i).lower j - 1 ≤ u j ∧ u j < (Q i).upper j + 1 := by
      by_cases hj : j = axis
      · subst j
        rcases hs with hs | hs <;> omega
      · rw [he j hj]
        omega
    exact ⟨max_le huB.1 hExpand.1, lt_min huB.2 hExpand.2⟩
  have hp := regionPathConnected_remove_nodes_with_collars
    (fun _ _ ⟨j, hs, he⟩ => ⟨j, hs.symm, fun k hk => (he k hk).symm⟩)
    I (fun i => (Q i).cells) collar hConnected
    (fun i hi => clippedBoxCollar_connected B (Q i) (hInside i hi) (hPositive i hi) (hNonspan i hi))
    (fun i hi => clippedBoxCollar_nonempty B (Q i) (hInside i hi) (hPositive i hi) (hNonspan i hi))
    hSafe hFront
  have hEq : B.cells \ (removed ∪ {u | ∃ i ∈ I, u ∈ (Q i).cells}) =
      U \ {u | ∃ i ∈ I, u ∈ (Q i).cells} := by ext u; simp only [U, Set.mem_diff, Set.mem_union]; tauto
  rw [hEq]
  refine ⟨hp, ?_⟩
  by_cases hI : I.Nonempty
  · obtain ⟨i, hi⟩ := hI
    obtain ⟨u, hu⟩ := clippedBoxCollar_nonempty B (Q i) (hInside i hi) (hPositive i hi) (hNonspan i hi)
    exact ⟨u, hSafe i hi hu⟩
  · have he : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    simpa only [he, Finset.notMem_empty, false_and, exists_false, Set.setOf_false, Set.diff_empty] using hNonempty

end ContinuousRectangleTilings
