import Theorems.RectangleTilingsRegularRoomExteriorCharts
import Theorems.RectangleTilingsEndpointNetworkExterior

/-! A retained regular room corner has a literal free neighbor in the late chart. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedRodExterior

/-- A regular room may touch the ambient wall or a centered tube.
Every nonspanning room still has a retained corner with an actual
adjacent site outside all full nodes and reserved tube cores. -/
theorem exists_regularRoomCorner_neighbor {ι ε : Type}
    (S : Finset ι) (T : Finset ε) (B : HalfOpenLatticeBox 3)
    (node : ι → HalfOpenLatticeBox 3) (outer core : ε → HalfOpenLatticeBox 3)
    (axis : ε → Fin 3) (g : ε → ℤ)
    (p : ι) (hp : p ∈ S) (inner : HalfOpenLatticeBox 3) (fat : ℤ)
    (hf : 0 < fat) (hRoom : AnnularRoomMargins (node p) inner fat)
    (removed : Finset AnnularRoomIndex) (hRemoved : removed ⊆ annularRoomArms)
    (hNest : (node p).IsNestedIn B) (hNonspan : NonspanningTwo B (node p))
    (hPair : (S : Set ι).Pairwise fun i j => (node i).SeparatedBy (node j) 1)
    (hShell : ∀ e ∈ T, StraightCorridorShell (outer e) (core e) (axis e) (g e))
    (hg : ∀ e ∈ T, 0 < g e)
    (hOutside : ∀ e ∈ T, Disjoint (outer e).cells (node p).cells)
    (hCentered : ∀ e ∈ T, ∀ x ∈ (node p).cells,
      x ∈ StraightCorridorShell.endSites (outer e) (core e) (axis e) →
      ∀ j ≠ axis e, inner.lower j ≤ x j ∧ x j < inner.upper j) :
    ∃ c : AnnularRetainedRoom (node p) inner removed, ∃ x ∈ c.cell.cells,
      ∃ y ∈ B.finsetCells \ (S.biUnion (fun u => (node u).finsetCells) ∪
        T.biUnion (fun e => (core e).finsetCells)), WireGridAdjacent y x := by
  obtain ⟨j, _, _, hRoomSide, _⟩ := hNonspan
  have chooseSide : ∃ side : Bool,
      if side then (node p).upper j < B.upper j else B.lower j < (node p).lower j := by
    rcases hRoomSide with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨side, hSide⟩ := chooseSide
  let c : AnnularRetainedRoom (node p) inner removed :=
    ⟨fun i => some (if i = j then side else false), annularRetainedCorner_mem hRoom hf hRemoved j side⟩
  let x := Function.update c.cell.lower j (if side then (node p).upper j - 1 else (node p).lower j)
  let y := Function.update x j (if side then x j + 1 else x j - 1)
  have hx : x ∈ c.cell.cells := by
    intro i
    have h := AnnularRetainedRoom.cell_width hRoom c i
    by_cases hi : i = j
    · subst i
      cases hs : side
      · have hEnd : c.cell.lower j = (node p).lower j := by
          simp [c, AnnularRetainedRoom.cell, annularGridCell, annularGridInterval, hs]
        simp only [x, hs, Bool.false_eq_true, if_false, Function.update_self, hEnd]
        omega
      · have hEnd : c.cell.upper j = (node p).upper j := by
          simp [c, AnnularRetainedRoom.cell, annularGridCell, annularGridInterval, hs]
        simp only [x, hs, if_true, Function.update_self, hEnd]
        omega
    · simp only [x, Function.update_of_ne hi, le_refl, true_and]
      omega
  have hxR : x ∈ (node p).cells :=
    c.cell_subset_outer (hRoom.nested hf.le) hx
  have hAlong (i : Fin 3) (hi : i ≠ j) : y i = x i := Function.update_of_ne hi _ _
  have hStep : WireGridAdjacent y x := by
    refine ⟨j, ?_, hAlong⟩
    cases side <;> simp [y]
  have hyPos : if side then y j = (node p).upper j else y j = (node p).lower j - 1 := by
    cases side <;> simp [x, y]
  have hy : y ∈ B.cells := by
    intro i
    obtain ⟨hl, _, hu⟩ := hNest i
    by_cases hi : i = j
    · subst i
      obtain ⟨hxl, hxu⟩ := hxR j
      cases side <;> simp only [Bool.false_eq_true, if_false, if_true] at hSide hyPos <;> omega
    · rw [hAlong i hi]
      exact ⟨hl.trans (hxR i).1, (hxR i).2.trans_le hu⟩
  have hyRoom (u : ι) (hu : u ∈ S) : y ∉ (node u).cells := by
    intro h
    by_cases he : p = u
    · subst u
      have hh := h j
      cases side <;> simp only [Bool.false_eq_true, if_false, if_true] at hyPos <;> omega
    · obtain ⟨i, hi | hi⟩ := hPair hp hu he
      all_goals
        have hs := hxR i
        have ht := h i
        have hDist : x i - 1 ≤ y i ∧ y i ≤ x i + 1 := by
          by_cases hh : i = j
          · subst i
            cases side <;> simp [y] <;> omega
          · rw [hAlong i hh]
            omega
        omega
  have hyTube (e : ε) (he : e ∈ T) : y ∉ (core e).cells := by
    intro hyC
    have hxO : x ∉ (outer e).cells := fun h => Set.disjoint_left.mp (hOutside e he) h hxR
    have hxC : x ∉ (core e).cells := by
      intro h
      apply hxO
      intro i
      have hn := (hShell e he).nested (hg e he).le i
      exact ⟨hn.1.trans (h i).1, (h i).2.trans_le hn.2.2⟩
    rcases (hShell e he).neighbour_mem_collar_or_end (hg e he) hxC hyC hStep.symm with h | h
    · exact hxO h.1
    · obtain ⟨i, hi⟩ : ∃ i : Fin 3, i ≠ axis e := exists_ne _
      have hr := hCentered e he x hxR h i hi
      have he := hx i
      change (annularGridInterval (node p) inner i (c.val i)).1 ≤ x i ∧
        x i < (annularGridInterval (node p) inner i (c.val i)).2 at he
      by_cases hi' : i = j
      · by_cases hh : side = true
        · simp [c, hi', hh, annularGridInterval] at he
          have hs : x j < inner.upper j := by simpa [hi'] using hr.2
          omega
        · have hs : side = false := by cases side <;> simp_all
          simp [c, hi', hs, annularGridInterval] at he
          have hh' : inner.lower j ≤ x j := by simpa [hi'] using hr.1
          omega
      · simp [c, hi', annularGridInterval] at he
        omega
  refine ⟨c, x, hx, y, Finset.mem_sdiff.mpr ⟨(B.mem_finsetCells_iff y).mpr hy, ?_⟩, hStep⟩
  rintro h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨u, hu, hyU⟩ := Finset.mem_biUnion.mp h
    exact hyRoom u hu (((node u).mem_finsetCells_iff y).mp hyU)
  · obtain ⟨e, he, hyE⟩ := Finset.mem_biUnion.mp h
    exact hyTube e he (((core e).mem_finsetCells_iff y).mp hyE)

end ContinuousRectangleTilings
