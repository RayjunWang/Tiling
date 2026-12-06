import Theorems.RectangleTilingsTerminalEscapeCollars

/-!
# Removing the inactive private columns after the terminal nodes

Private columns are strictly interior. Their actual one-cell annuli are
connected and avoid the previously removed escape pieces by literal
one-unit box separation. No clearance from these columns was required
while the terminal-node collars were removed.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapes

def columnCollarOuter (Q : HalfOpenLatticeBox 2) : HalfOpenLatticeBox 2 :=
  ⟨fun j => Q.lower j - 1, fun j => Q.upper j + 1⟩

theorem column_collar_connected (Q : HalfOpenLatticeBox 2)
    (hPos : ∀ j, Q.lower j < Q.upper j) :
    RegionPathConnected LatticeUnitAdjacent ((columnCollarOuter Q).cells \ Q.cells) := by
  have hNest : Q.IsNestedIn (columnCollarOuter Q) :=
    fun j => ⟨by dsimp [columnCollarOuter]; omega, (hPos j).le, by dsimp [columnCollarOuter]; omega⟩
  intro u v hu hv
  have hu' : u ∈ (columnCollarOuter Q).finsetCells \ Q.finsetCells :=
    Finset.mem_sdiff.mpr ⟨((columnCollarOuter Q).mem_finsetCells_iff _).mpr hu.1,
      fun h => hu.2 ((Q.mem_finsetCells_iff _).mp h)⟩
  have hv' : v ∈ (columnCollarOuter Q).finsetCells \ Q.finsetCells :=
    Finset.mem_sdiff.mpr ⟨((columnCollarOuter Q).mem_finsetCells_iff _).mpr hv.1,
      fun h => hv.2 ((Q.mem_finsetCells_iff _).mp h)⟩
  have hp := shell_unit_connected (columnCollarOuter Q) Q hNest hPos 0 1 (by decide)
    false false (by change Q.lower 0 - 1 < Q.lower 0; omega)
      (by change Q.lower 1 - 1 < Q.lower 1; omega) u v hu' hv'
  apply Relation.ReflTransGen.mono ?_ hp
  intro x z h
  have hx := Finset.mem_sdiff.mp h.1
  have hz := Finset.mem_sdiff.mp h.2.1
  exact ⟨⟨((columnCollarOuter Q).mem_finsetCells_iff _).mp hx.1,
      fun h => hx.2 ((Q.mem_finsetCells_iff _).mpr h)⟩,
    ⟨((columnCollarOuter Q).mem_finsetCells_iff _).mp hz.1,
      fun h => hz.2 ((Q.mem_finsetCells_iff _).mpr h)⟩, h.2.2⟩

theorem column_collar_nonempty (Q : HalfOpenLatticeBox 2)
    (hPos : ∀ j, Q.lower j < Q.upper j) :
    ((columnCollarOuter Q).cells \ Q.cells).Nonempty := by
  let u := Function.update Q.lower 0 (Q.lower 0 - 1)
  refine ⟨u, ?_, ?_⟩
  · intro j
    by_cases hj : j = 0
    · subst j
      simp only [u, Function.update_self]
      change Q.lower 0 - 1 ≤ Q.lower 0 - 1 ∧ Q.lower 0 - 1 < Q.upper 0 + 1
      have hh := hPos 0
      omega
    · simp only [u, Function.update_of_ne hj]
      change Q.lower j - 1 ≤ Q.lower j ∧ Q.lower j < Q.upper j + 1
      have hh := hPos j
      omega
  · intro hu
    have hh := (hu 0).1
    simp only [u, Function.update_self] at hh
    omega

theorem column_collar_avoids (Q T : HalfOpenLatticeBox 2) (hSep : Q.SeparatedBy T 1) :
    Disjoint (columnCollarOuter Q).cells T.cells := by
  obtain ⟨j, h | h⟩ := hSep
  all_goals
    apply Set.disjoint_left.mpr
    intro u hu hv
    have hq := hu j
    have ht := hv j
    change Q.lower j - 1 ≤ u j ∧ u j < Q.upper j + 1 at hq
    omega

theorem column_exposed_frontier (B Q : HalfOpenLatticeBox 2) {u v : Site 2}
    (hu : u ∈ B.cells \ Q.cells) (hv : v ∈ Q.cells) (hUV : LatticeUnitAdjacent u v) :
    u ∈ (columnCollarOuter Q).cells \ Q.cells := by
  refine ⟨?_, hu.2⟩
  obtain ⟨axis, hs, he⟩ := hUV
  intro j
  have hj := hv j
  change Q.lower j - 1 ≤ u j ∧ u j < Q.upper j + 1
  by_cases heq : j = axis
  · subst j
    rcases hs with hs | hs <;> omega
  · rw [he j heq]
    omega

/-- The second, column-removal phase of the actual slice construction.
The active terminal pieces may touch the ambient boundary. The private
column footprints are removed only after those pieces, and every local
avoidance fact is proved from separation of literal rectangles. -/
theorem escapes_and_columns_exterior_connected {ι κ : Type} (I : Finset ι) (J : Finset κ)
    (a : ℕ) (B : HalfOpenLatticeBox 2) (T : ι → HalfOpenLatticeBox 2)
    (q : ι → Site 2) (y : ι → ℤ) (Q : κ → HalfOpenLatticeBox 2)
    (hEscapes : RegionPathConnected LatticeUnitAdjacent
      (B.cells \ {u | ∃ i ∈ I, u ∈ cells a (T i) (q i) (y i)}))
    (hInside : ∀ j ∈ J, ∀ k, B.lower k < (Q j).lower k ∧ (Q j).upper k < B.upper k)
    (hPos : ∀ j ∈ J, ∀ k, (Q j).lower k < (Q j).upper k)
    (hColumns : (J : Set κ).Pairwise fun i j => (Q i).SeparatedBy (Q j) 1)
    (hForeign : ∀ j ∈ J, ∀ i ∈ I, ∀ k : Fin 3, (Q j).SeparatedBy (piece a (T i) (q i) (y i) k) 1) :
    RegionPathConnected LatticeUnitAdjacent
      (B.cells \ ({u | ∃ i ∈ I, u ∈ cells a (T i) (q i) (y i)} ∪
        {u | ∃ j ∈ J, u ∈ (Q j).cells})) := by
  classical
  let U := B.cells \ {u | ∃ i ∈ I, u ∈ cells a (T i) (q i) (y i)}
  let collar (j : κ) := (columnCollarOuter (Q j)).cells \ (Q j).cells
  have hSafe (j : κ) (hj : j ∈ J) : collar j ⊆ U \ {u | ∃ k ∈ J, u ∈ (Q k).cells} := by
    intro u hu
    have hAmbient : u ∈ B.cells := by
      intro k
      have huj := hu.1 k
      have hm := hInside j hj k
      change (Q j).lower k - 1 ≤ u k ∧ u k < (Q j).upper k + 1 at huj
      omega
    refine ⟨⟨hAmbient, ?_⟩, ?_⟩
    · rintro ⟨i, hi, hui⟩
      obtain ⟨k, _, huk⟩ := Finset.mem_biUnion.mp hui
      exact Set.disjoint_left.mp (column_collar_avoids (Q j) _ (hForeign j hj i hi k))
        hu.1 (((piece a (T i) (q i) (y i) k).mem_finsetCells_iff _).mp huk)
    · rintro ⟨k, hk, huk⟩
      by_cases he : j = k
      · subst k
        exact hu.2 huk
      · exact Set.disjoint_left.mp (column_collar_avoids (Q j) (Q k) (hColumns hj hk he)) hu.1 huk
  have hp := regionPathConnected_remove_nodes_with_collars
    (fun u v ⟨j, hs, he⟩ => ⟨j, hs.symm, fun k hk => (he k hk).symm⟩)
    J (fun j => (Q j).cells) collar hEscapes
    (fun j hj => column_collar_connected (Q j) (hPos j hj))
    (fun j hj => column_collar_nonempty (Q j) (hPos j hj)) hSafe
    (fun j _ u v hu _ hv huv => column_exposed_frontier B (Q j) ⟨hu.1.1, hu.2⟩ hv huv)
  have hEq : U \ {u | ∃ j ∈ J, u ∈ (Q j).cells} =
      B.cells \ ({u | ∃ i ∈ I, u ∈ cells a (T i) (q i) (y i)} ∪
        {u | ∃ j ∈ J, u ∈ (Q j).cells}) := by
    ext u
    simp only [U, Set.mem_diff, Set.mem_union]
    tauto
  rwa [hEq] at hp

/-- Concrete finite terminal-and-column exterior theorem. Every
connectivity input of the preceding two removal phases is now discharged
from local bounds, source-room separation and literal column clearance. -/
theorem separated_escapes_and_columns_exterior_connected {ι κ : Type}
    (I : Finset ι) (J : Finset κ) (a : ℕ) (ha : 0 < a)
    (B : HalfOpenLatticeBox 2) (T : ι → HalfOpenLatticeBox 2)
    (q : ι → Site 2) (y : ι → ℤ) (D R : ℤ) (Q : κ → HalfOpenLatticeBox 2)
    (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hT : ∀ i ∈ I, (T i).IsNestedIn B)
    (hFat : ∀ i ∈ I, ∀ j, (a : ℤ) ≤ (T i).upper j - (T i).lower j)
    (hQInside : ∀ i ∈ I, ∀ j, B.lower j < q i j ∧ q i j + (a : ℤ) < B.upper j)
    (hyInside : ∀ i ∈ I, B.lower 1 ≤ y i ∧ y i + (a : ℤ) ≤ B.upper 1)
    (hQ : ∀ i ∈ I, ∀ j, |q i j - (T i).lower j| ≤ D)
    (hy : ∀ i ∈ I, |y i - (T i).lower 1| ≤ R)
    (hRoom : ∀ i ∈ I, ∀ j, (T i).upper j - (T i).lower j + 2 * (D + R) < B.upper j - B.lower j)
    (hSep : ∀ i ∈ I, ∀ k ∈ I, i ≠ k → ∃ j,
      (T i).upper j + 2 * (D + R) + 1 ≤ (T k).lower j ∨
        (T k).upper j + 2 * (D + R) + 1 ≤ (T i).lower j)
    (hInside : ∀ j ∈ J, ∀ k, B.lower k < (Q j).lower k ∧ (Q j).upper k < B.upper k)
    (hPos : ∀ j ∈ J, ∀ k, (Q j).lower k < (Q j).upper k)
    (hColumns : (J : Set κ).Pairwise fun i j => (Q i).SeparatedBy (Q j) 1)
    (hForeign : ∀ j ∈ J, ∀ i ∈ I, ∀ k : Fin 3, (Q j).SeparatedBy (piece a (T i) (q i) (y i) k) 1) :
    RegionPathConnected LatticeUnitAdjacent
      (B.cells \ ({u | ∃ i ∈ I, u ∈ cells a (T i) (q i) (y i)} ∪
        {u | ∃ j ∈ J, u ∈ (Q j).cells})) := by
  exact escapes_and_columns_exterior_connected I J a B T q y Q
    (separated_escapes_exterior_connected I a ha B T q y D R hD hR hT hFat hQInside hyInside hQ hy hRoom hSep)
    hInside hPos hColumns hForeign

end ContinuousRectangleTilings.TerminalEscapes
