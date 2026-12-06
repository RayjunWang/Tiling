import Theorems.RectangleTilingsReindexNativeLead
import Theorems.RectangleTilingsPeriodicRodExterior

/-! Build the actual regular endpoint chart around a native lead network. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedRodExterior

/-- Interior cuts have a common coarse phase and keep literal margins
from each exceptional ambient wall. Wall contacts remain at the exact
physical wall even when it belongs to a different phase. -/
def IsCoarseAtlasCut (B : HalfOpenLatticeBox 3) (phase : Site 3) (period fat : ℕ)
    (j : Fin 3) (x : ℤ) : Prop :=
  x = B.lower j ∨ x = B.upper j ∨
    (Int.ModEq (period : ℤ) x (phase j) ∧ B.lower j + (fat : ℤ) ≤ x ∧ x + (fat : ℤ) ≤ B.upper j)

theorem coarseAtlasCut_gap (B : HalfOpenLatticeBox 3) (phase : Site 3) (period fat : ℕ)
    (j : Fin 3) (hFat : fat ≤ period) (hWidth : (fat : ℤ) ≤ B.upper j - B.lower j)
    (x y : ℤ) (hx : IsCoarseAtlasCut B phase period fat j x)
    (hy : IsCoarseAtlasCut B phase period fat j y) (hxy : x < y) :
    (fat : ℤ) ≤ y - x := by
  have hNN := Int.natCast_nonneg fat
  rcases hx with rfl | rfl | ⟨hX, hXL, hXU⟩ <;> rcases hy with rfl | rfl | ⟨hY, hYL, hYU⟩
  all_goals try omega
  have hp := Int.modEq_iff_dvd.mp (hX.trans hY.symm)
  exact (Int.ofNat_le.mpr hFat).trans (Int.le_of_dvd (sub_pos.mpr hxy) hp)

/-- The common regular chart is built from the actual native node
and lead-core cuts, with a bound on its cell count independent of their
literal lengths. The only exceptional cuts are the ambient walls. -/
theorem exists_coarseLeadNetwork_exterior_three {ι ε : Type}
    (S : Finset ι) (T : Finset ε) (B : HalfOpenLatticeBox 3)
    (node : ι → HalfOpenLatticeBox 3) (outer core : ε → HalfOpenLatticeBox 3)
    (axis : ε → Fin 3) (g : ε → ℤ) (phase : Site 3) (period fat : ℕ)
    (hFat : fat ≤ period) (hWidth : ∀ j, (fat : ℤ) ≤ B.upper j - B.lower j)
    (hNode : ∀ i ∈ S, ∀ j, IsCoarseAtlasCut B phase period fat j ((node i).lower j) ∧
      IsCoarseAtlasCut B phase period fat j ((node i).upper j))
    (hCore : ∀ e ∈ T, ∀ j, IsCoarseAtlasCut B phase period fat j ((core e).lower j) ∧
      IsCoarseAtlasCut B phase period fat j ((core e).upper j))
    (hNodeNest : ∀ i ∈ S, (node i).IsNestedIn B)
    (hNodePos : ∀ i ∈ S, ∀ j, (node i).lower j < (node i).upper j)
    (hNonspan : ∀ i ∈ S, NonspanningTwo B (node i))
    (hNodePair : (S : Set ι).Pairwise fun i k => (node i).SeparatedBy (node k) 1)
    (hShell : ∀ e ∈ T, StraightCorridorShell (outer e) (core e) (axis e) (g e))
    (hg : ∀ e ∈ T, 0 < g e)
    (hOuterNest : ∀ e ∈ T, (outer e).IsNestedIn B)
    (hOuterNode : ∀ e ∈ T, ∀ i ∈ S, Disjoint (outer e).cells (node i).cells)
    (hEnds : ∀ e ∈ T, TubeEndAttachment S B node (outer e) (core e) (axis e))
    (hTubePair : ∀ e ∈ T, ∀ f ∈ T, e ≠ f → Disjoint (outer e).cells (core f).cells)
    (hNE : (B.finsetCells \ (S.biUnion (fun i => (node i).finsetCells) ∪
      T.biUnion fun e => (core e).finsetCells)).Nonempty) :
    let atlas := endpointLevels (S.disjSum T) B (Sum.elim node core)
    let N := 2 * (S.card + T.card) + 2
    ∃ A : ExteriorFatChart fat (B.finsetCells \ (S.biUnion (fun i => (node i).finsetCells) ∪
      T.biUnion fun e => (core e).finsetCells)),
      A.count ≤ (N * N) ^ 3 ∧ ∀ v, (A.cell v).IsGridCell atlas := by
  classical
  intro atlas N
  let boxes := Sum.elim node core
  let I := S.disjSum T
  have hMem (u : ι ⊕ ε) (hu : u ∈ I) (j : Fin 3) :
      IsCoarseAtlasCut B phase period fat j ((boxes u).lower j) ∧
      IsCoarseAtlasCut B phase period fat j ((boxes u).upper j) := by
    cases u with
    | inl u => exact hNode u (Finset.inl_mem_disjSum.mp hu) j
    | inr u => exact hCore u (Finset.inr_mem_disjSum.mp hu) j
  have hAxis (j : Fin 3) (x : ℤ) (hx : x ∈ atlas j) : IsCoarseAtlasCut B phase period fat j x := by
    change x ∈ endpointLevels I B boxes j at hx
    simp only [endpointLevels, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with rfl | rfl | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact (hMem u hu j).1
    · exact (hMem u hu j).2
  have hCuts (u : ι ⊕ ε) (hu : u ∈ I) (j : Fin 3) :
      (boxes u).lower j ∈ atlas j ∧ (boxes u).upper j ∈ atlas j := by
    change _ ∈ endpointLevels I B boxes j ∧ _ ∈ endpointLevels I B boxes j
    simp only [endpointLevels, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    exact ⟨Or.inr (Or.inr (Or.inl ⟨u, hu, rfl⟩)), Or.inr (Or.inr (Or.inr ⟨u, hu, rfl⟩))⟩
  apply exists_attachedTubeNetwork_fatChart S T B node outer core axis g hNodeNest hNodePos hNonspan
    hNodePair hShell hg hOuterNest hOuterNode hEnds hTubePair atlas N fat
  · intro j
    simpa only [atlas, N, I, boxes, Finset.card_disjSum] using endpointLevels_card I B boxes j
  · intro j
    simp [atlas, endpointLevels]
  · exact fun i hi j => hCuts (.inl i) (Finset.inl_mem_disjSum.mpr hi) j
  · exact fun e he j => hCuts (.inr e) (Finset.inr_mem_disjSum.mpr he) j
  · exact fun j x y hx hy hxy => coarseAtlasCut_gap B phase period fat j hFat (hWidth j) x y
      (hAxis j x hx) (hAxis j y hy) hxy
  · exact hNE

end ContinuousRectangleTilings
