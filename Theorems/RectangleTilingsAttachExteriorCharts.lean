import Theorems.RectangleTilingsLocalCohortExterior

/-! Join exceptional local charts to a connected coarse exterior. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

structure ExteriorFatChart (fat : ℤ) (region : Finset (Site 3)) where
  count : ℕ
  cell : Fin count → HalfOpenLatticeBox 3
  root : Fin count
  cover : (Finset.univ.biUnion fun v => (cell v).finsetCells) = region
  disjoint : Pairwise fun v w => Disjoint (cell v).cells (cell w).cells
  width : ∀ v j, fat ≤ (cell v).upper j - (cell v).lower j
  connected : ∀ v, Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent fat (cell u) (cell v)) root v

namespace ExteriorFatChart

variable {fat : ℤ} {region : Finset (Site 3)}

theorem cell_subset (A : ExteriorFatChart fat region) (v : Fin A.count) : (A.cell v).finsetCells ⊆ region := by
  intro x hx
  exact A.cover ▸ Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hx⟩

theorem face_of_full_upper_interface (A : ExteriorFatChart fat region) (enclosure neighbor : HalfOpenLatticeBox 3)
    (axis : Fin 3) (hFat : 0 < fat) (hNested : region ⊆ enclosure.finsetCells)
    (hMeet : enclosure.upper axis = neighbor.lower axis)
    (hCover : ∀ j ≠ axis, neighbor.lower j ≤ enclosure.lower j ∧ enclosure.upper j ≤ neighbor.upper j)
    (x : Site 3) (hx : x ∈ region) (hX : x axis + 1 = enclosure.upper axis) :
    ∃ v, FatRectangularFaceAdjacent fat (neighbor) (A.cell v) := by
  rw [← A.cover] at hx
  obtain ⟨v, _, hx⟩ := Finset.mem_biUnion.mp hx
  have hSub : (A.cell v).finsetCells ⊆ enclosure.finsetCells := (A.cell_subset v).trans hNested
  have hWide (j : Fin 3) : (A.cell v).lower j < (A.cell v).upper j := by
    have h := A.width v j
    omega
  have hLower : (A.cell v).lower ∈ (A.cell v).finsetCells :=
    ((A.cell v).mem_finsetCells_iff _).mpr (fun j => ⟨le_rfl, hWide j⟩)
  have hL (j : Fin 3) : enclosure.lower j ≤ (A.cell v).lower j :=
    ((enclosure.mem_finsetCells_iff _).mp (hSub hLower) j).1
  let last : Site 3 := fun j => (A.cell v).upper j - 1
  have hLast : last ∈ (A.cell v).finsetCells := by
    apply ((A.cell v).mem_finsetCells_iff _).mpr
    intro j
    have h := hWide j
    change (A.cell v).lower j ≤ (A.cell v).upper j - 1 ∧ (A.cell v).upper j - 1 < (A.cell v).upper j
    omega
  have hU (j : Fin 3) : (A.cell v).upper j ≤ enclosure.upper j := by
    have h := ((enclosure.mem_finsetCells_iff _).mp (hSub hLast) j).2
    change (A.cell v).upper j - 1 < enclosure.upper j at h
    omega
  refine ⟨v, axis, Or.inr ?_, ?_⟩
  · have hu := ((A.cell v).mem_finsetCells_iff _).mp hx axis |>.2
    have h := hU axis
    omega
  · intro j hj
    obtain ⟨hl, hu⟩ := hCover j hj
    rw [min_eq_right ((hU j).trans hu), max_eq_right (hl.trans (hL j))]
    exact A.width v j

/-- Each exceptional room keeps its independent cut levels. Only one
fat connection to a coarse cell is needed for each local chart. -/
theorem attach_preserving {ι : Type*} [Fintype ι] (A : ExteriorFatChart fat region)
    (pieces : ι → Finset (Site 3)) (patch : ∀ p, ExteriorFatChart fat (pieces p))
    (hOuter : ∀ p, Disjoint region (pieces p))
    (hPair : Pairwise fun p q => Disjoint (pieces p) (pieces q))
    (hFace : ∀ p, ∃ v w, FatRectangularFaceAdjacent fat (A.cell v) ((patch p).cell w)) :
    ∃ C : ExteriorFatChart fat (region ∪ Finset.univ.biUnion pieces),
      C.count = A.count + ∑ p : ι, (patch p).count ∧
      (∀ v : Fin A.count, ∃ w, C.cell w = A.cell v) ∧
      ∀ p (v : Fin (patch p).count), ∃ w, C.cell w = (patch p).cell v := by
  classical
  let ξ := Fin A.count ⊕ (Σ p, Fin (patch p).count)
  let box : ξ → HalfOpenLatticeBox 3 := Sum.elim A.cell (fun p => (patch p.1).cell p.2)
  let adj (a b : ξ) := FatRectangularFaceAdjacent fat (box a) (box b)
  let whole := region ∪ Finset.univ.biUnion pieces
  have hExact : Finset.univ.biUnion (fun a : ξ => (box a).finsetCells) = whole := by
    ext x
    simp only [whole, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      cases j with
      | inl v => exact Or.inl (A.cell_subset v hj)
      | inr s => exact Or.inr ⟨s.1, (patch s.1).cell_subset s.2 hj⟩
    · rintro (hx | ⟨p, hx⟩)
      · rw [← A.cover] at hx
        obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hx
        exact ⟨Sum.inl v, hv⟩
      · rw [← (patch p).cover] at hx
        obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hx
        exact ⟨Sum.inr ⟨p, v⟩, hv⟩
  have hD (p : ι) (v : Fin A.count) (w : Fin (patch p).count) : Disjoint (A.cell v).cells ((patch p).cell w).cells := by
    apply Set.disjoint_left.mpr
    intro x hx hw
    exact Finset.disjoint_left.mp (hOuter p) (A.cell_subset v ((A.cell v).mem_finsetCells_iff _ |>.mpr hx))
      ((patch p).cell_subset w (((patch p).cell w).mem_finsetCells_iff _ |>.mpr hw))
  have hDis : Pairwise (fun a b : ξ => Disjoint (box a).cells (box b).cells) := by
    intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b => exact A.disjoint (fun h => hab (congrArg Sum.inl h))
      | inr b => exact hD b.1 a b.2
    | inr a =>
      cases b with
      | inl b => exact (hD a.1 b a.2).symm
      | inr b =>
        obtain ⟨p, v⟩ := a
        obtain ⟨q, w⟩ := b
        by_cases h : p = q
        · subst q
          exact (patch p).disjoint (fun he => hab (congrArg (fun v : Fin (patch p).count => (Sum.inr ⟨p, v⟩ : ξ)) he))
        · apply Set.disjoint_left.mpr
          intro x hx hy
          exact Finset.disjoint_left.mp (hPair h)
            ((patch p).cell_subset v (((patch p).cell v).mem_finsetCells_iff _ |>.mpr hx))
            ((patch q).cell_subset w (((patch q).cell w).mem_finsetCells_iff _ |>.mpr hy))
  have hWidth (a : ξ) (j : Fin 3) : fat ≤ (box a).upper j - (box a).lower j := by
    cases a with
    | inl a => exact A.width a j
    | inr a => exact (patch a.1).width a.2 j
  have hConn (x : ξ) : Relation.ReflTransGen adj (Sum.inl A.root) x := by
    have hOld (v : Fin A.count) : Relation.ReflTransGen adj (Sum.inl A.root) (Sum.inl v) :=
      Relation.ReflTransGen.lift Sum.inl (fun _ _ h => h) (A.connected v)
    cases x with
    | inl v => exact hOld v
    | inr x =>
      obtain ⟨p, v⟩ := x
      obtain ⟨w, s, hS⟩ := hFace p
      let inject (u : Fin (patch p).count) : ξ := Sum.inr ⟨p, u⟩
      have hLocal (u : Fin (patch p).count) : Relation.ReflTransGen adj (inject (patch p).root) (inject u) :=
        Relation.ReflTransGen.lift inject (fun _ _ h => h) ((patch p).connected u)
      have hBack := Relation.ReflTransGen.symmetric (fun _ _ h => fatRectangularFaceAdjacent_symm fat h) (hLocal s)
      have hEdge : adj (Sum.inl w) (inject s) := hS
      exact ((hOld w).tail hEdge).trans (hBack.trans (hLocal v))
  let n := Fintype.card ξ
  let e : Fin n ≃ ξ := (Fintype.equivFin ξ).symm
  let cell := box ∘ e
  refine ⟨⟨n, cell, e.symm (Sum.inl A.root), ?_, ?_, (fun v j => hWidth (e v) j), ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · change (Finset.univ.biUnion fun v => (cell v).finsetCells) = whole
    rw [← hExact]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨v, hv⟩ => ⟨e v, hv⟩,
      fun ⟨v, hv⟩ => ⟨e.symm v, by simpa only [cell, Function.comp_apply, Equiv.apply_symm_apply] using hv⟩⟩
  · exact fun _ _ h => hDis (e.injective.ne h)
  · intro v
    have hp : Relation.ReflTransGen (fun u v : Fin n => FatRectangularFaceAdjacent fat (cell u) (cell v))
        (e.symm (Sum.inl A.root)) (e.symm (e v)) :=
      Relation.ReflTransGen.lift e.symm (fun x y h => by simpa only [cell, Function.comp_apply,
        Equiv.apply_symm_apply] using (show FatRectangularFaceAdjacent fat (box x) (box y) from h)) (hConn (e v))
    simpa only [Equiv.symm_apply_apply] using hp
  · simp [n, ξ, Fintype.card_sum, Fintype.card_sigma]
  · intro v
    exact ⟨e.symm (Sum.inl v), by simp only [cell, Function.comp_apply, Equiv.apply_symm_apply, box, Sum.elim_inl]⟩
  · intro p v
    exact ⟨e.symm (Sum.inr ⟨p, v⟩), by simp only [cell, Function.comp_apply, Equiv.apply_symm_apply, box, Sum.elim_inr]⟩

theorem attach {ι : Type*} [Fintype ι] (A : ExteriorFatChart fat region)
    (pieces : ι → Finset (Site 3)) (patch : ∀ p, ExteriorFatChart fat (pieces p))
    (hOuter : ∀ p, Disjoint region (pieces p))
    (hPair : Pairwise fun p q => Disjoint (pieces p) (pieces q))
    (hFace : ∀ p, ∃ v w, FatRectangularFaceAdjacent fat (A.cell v) ((patch p).cell w)) :
    ∃ C : ExteriorFatChart fat (region ∪ Finset.univ.biUnion pieces),
      C.count = A.count + ∑ p : ι, (patch p).count := by
  obtain ⟨C, hCount, _, _⟩ := A.attach_preserving pieces patch hOuter hPair hFace
  exact ⟨C, hCount⟩

end ExteriorFatChart
end ContinuousRectangleTilings
