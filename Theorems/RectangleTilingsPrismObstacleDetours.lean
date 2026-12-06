import Theorems.RectangleTilingsNetworkExteriorDetours

/-! Detours around a planar track confined to a vertical band. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

private theorem axisSlab_cells_iff (B : HalfOpenLatticeBox 3) (i : Fin 3)
    (l u : ℤ) (x : Site 3) :
    x ∈ (B.axisSlab i l u).cells ↔
      (l ≤ x i ∧ x i < u) ∧ ∀ j ≠ i, B.lower j ≤ x j ∧ x j < B.upper j := by
  constructor
  · intro h
    exact ⟨by simpa [HalfOpenLatticeBox.axisSlab] using h i,
      fun j hj => by simpa [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using h j⟩
  · intro h j
    by_cases hj : j = i
    · subst j
      simpa [HalfOpenLatticeBox.axisSlab] using h.1
    · simpa [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using h.2 j hj

private theorem point_path_along_axis {V : Set (Site 3)} (x : Site 3) (i : Fin 3) (a b : ℤ)
    (h : ∀ z, min a b ≤ z → z ≤ max a b → Function.update x i z ∈ V) :
    Relation.ReflTransGen (fun x y => x ∈ V ∧ y ∈ V ∧ WireGridAdjacent x y)
      (Function.update x i a) (Function.update x i b) := by
  let point : HalfOpenLatticeBox 3 := ⟨x, fun j => x j + 1⟩
  let B := point.axisSlab i (min a b) (max a b + 1)
  have hm {z : ℤ} (h₁ : min a b ≤ z) (h₂ : z ≤ max a b) :
      Function.update x i z ∈ B.cells := by
    apply (axisSlab_cells_iff point i _ _ _).mpr
    refine ⟨by simpa using And.intro h₁ (Int.lt_add_one_iff.mpr h₂), ?_⟩
    intro j hj
    simp [point, Function.update_of_ne hj]
  have hs : B.cells ⊆ V := by
    intro u hu
    obtain ⟨hI, hOther⟩ := (axisSlab_cells_iff point i _ _ _).mp hu
    have hEq : Function.update x i (u i) = u := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      · rw [Function.update_of_ne hj]
        have hb := hOther j hj
        change x j ≤ u j ∧ u j < x j + 1 at hb
        omega
    rw [← hEq]
    exact h _ hI.1 (Int.lt_add_one_iff.mp hI.2)
  exact regionPath_mono (B.facePathConnected (hm (min_le_left _ _) (le_max_left _ _))
    (hm (min_le_right _ _) (le_max_right _ _))) hs

/-- The complement of a track with arbitrary horizontal cross section
in a strict interior normal band is connected. A vacant pillar joins
the full lower and upper slices. No planar connectivity is needed. -/
theorem HalfOpenLatticeBox.prismObstacle_complement_connected
    (B : HalfOpenLatticeBox 3) (i : Fin 3) (lo hi : ℤ) (H : Set (Site 3))
    (hInvariant : ∀ x z, Function.update x i z ∈ H ↔ x ∈ H)
    (hLo : B.lower i < lo) (hHi : hi < B.upper i) (hBand : lo ≤ hi)
    (w : Site 3) (hw : w ∈ B.cells) (hVacant : w ∉ H) :
    RegionPathConnected WireGridAdjacent (B.cells \ {x | x ∈ H ∧ lo ≤ x i ∧ x i < hi}) := by
  let V := B.cells \ {x | x ∈ H ∧ lo ≤ x i ∧ x i < hi}
  let top := B.upper i - 1
  let dst := Function.update w i top
  have ht : hi ≤ top := by omega
  have hTop : ∀ {x}, x ∈ B.cells → Function.update x i top ∈ (B.axisSlab i top (B.upper i)).cells := by
    intro x hx
    apply (axisSlab_cells_iff B i _ _ _).mpr
    have htop : top < B.upper i := by dsimp [top]; omega
    exact ⟨by simpa using And.intro (le_refl top) htop,
      fun j hj => by simpa only [Function.update_of_ne hj] using hx j⟩
  have hTopSub : (B.axisSlab i top (B.upper i)).cells ⊆ V := by
    intro x hx
    obtain ⟨hz, hs⟩ := (axisSlab_cells_iff B i _ _ _).mp hx
    refine ⟨fun j => ?_, fun h => not_lt_of_ge (ht.trans hz.1) h.2.2⟩
    by_cases hj : j = i
    · subst j
      exact ⟨by omega, hz.2⟩
    · exact hs j hj
  have hLowSub : (B.axisSlab i (B.lower i) lo).cells ⊆ V := by
    intro x hx
    obtain ⟨hz, hs⟩ := (axisSlab_cells_iff B i _ _ _).mp hx
    refine ⟨fun j => ?_, fun h => (not_le_of_gt hz.2) h.2.1⟩
    by_cases hj : j = i
    · subst j
      exact ⟨hz.1, by omega⟩
    · exact hs j hj
  have hUpdate (x : Site 3) (hx : x ∈ B.cells) (z : ℤ) (hl : B.lower i ≤ z) (hu : z < B.upper i) :
      Function.update x i z ∈ B.cells := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa using And.intro hl hu
    · simpa only [Function.update_of_ne hj] using hx j
  have hLift (x : Site 3) (hx : x ∈ B.cells) (hLiftable : x ∉ H ∨ hi ≤ x i) :
      Relation.ReflTransGen (fun x y => x ∈ V ∧ y ∈ V ∧ WireGridAdjacent x y) x
        (Function.update x i top) := by
    have hz := hx i
    have hb : x i ≤ top := by dsimp [top]; omega
    have hp := point_path_along_axis (V := V) x i (x i) top (fun z hl hu => by
      rw [min_eq_left hb] at hl
      rw [max_eq_right hb] at hu
      refine ⟨hUpdate x hx z (hz.1.trans hl) (by dsimp [top] at hu; omega), ?_⟩
      intro h
      rcases hLiftable with hn | hk
      · exact hn ((hInvariant x z).mp h.1)
      · have h2 : z < hi := by simpa using h.2.2
        omega)
    simpa only [Function.update_eq_self] using hp
  have hTo (x : Site 3) (hx : x ∈ V) :
      Relation.ReflTransGen (fun x y => x ∈ V ∧ y ∈ V ∧ WireGridAdjacent x y) x dst := by
    by_cases h : x i < lo
    · let y := Function.update w i (x i)
      have hxl : x ∈ (B.axisSlab i (B.lower i) lo).cells :=
        (axisSlab_cells_iff B i _ _ _).mpr ⟨⟨(hx.1 i).1, h⟩, fun j _ => hx.1 j⟩
      have hy : y ∈ (B.axisSlab i (B.lower i) lo).cells := by
        apply (axisSlab_cells_iff B i _ _ _).mpr
        exact ⟨by simpa [y] using And.intro (hx.1 i).1 h,
          fun j hj => by simpa only [y, Function.update_of_ne hj] using hw j⟩
      have hFirst := regionPath_mono ((B.axisSlab i (B.lower i) lo).facePathConnected hxl hy) hLowSub
      have hNext := hLift y (hLowSub hy).1 (Or.inl (fun hy => hVacant ((hInvariant w (x i)).mp hy)))
      simpa only [y, Function.update_idem] using hFirst.trans hNext
    · have hCan : x ∉ H ∨ hi ≤ x i := by
        by_cases hz : hi ≤ x i
        · exact Or.inr hz
        · exact Or.inl (fun hH => hx.2 ⟨hH, by omega, by omega⟩)
      exact (hLift x hx.1 hCan).trans (regionPath_mono
        ((B.axisSlab i top (B.upper i)).facePathConnected (hTop hx.1) (hTop hw)) hTopSub)
  intro x y hx hy
  exact (hTo x hx).trans (Relation.ReflTransGen.symmetric
    (fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩) (hTo y hy))

/-- A prismatic track can be removed with detours inside its envelope.
A literal attachment to a previously removed room is allowed through
the condition on touching sites outside the envelope. -/
theorem HalfOpenLatticeBox.ambient_sdiff_prismObstacle_connected
    (B : HalfOpenLatticeBox 3) (i : Fin 3) (lo hi : ℤ) (H : Set (Site 3))
    (hInvariant : ∀ x z, Function.update x i z ∈ H ↔ x ∈ H)
    (hLo : B.lower i < lo) (hHi : hi < B.upper i) (hBand : lo ≤ hi)
    (w : Site 3) (hw : w ∈ B.cells) (hVacant : w ∉ H)
    (ambient : Set (Site 3)) (hAmbient : RegionPathConnected WireGridAdjacent ambient) :
    let O := {x : Site 3 | x ∈ H ∧ lo ≤ x i ∧ x i < hi}
    B.cells \ O ⊆ ambient →
    (∀ x ∈ ambient \ O, ∀ y ∈ O ∩ ambient, WireGridAdjacent x y → x ∈ B.cells) →
    RegionPathConnected WireGridAdjacent (ambient \ O) := by
  intro O hCollar hTouch
  apply regionPathConnected_sdiff_of_collar (fun _ _ h => h.symm) hAmbient
    (B.prismObstacle_complement_connected i lo hi H hInvariant hLo hHi hBand w hw hVacant)
    ⟨w, hw, fun h => hVacant h.1⟩
    (fun _ h => ⟨hCollar h, h.2⟩)
  intro x y hx hy hY hxy
  exact ⟨hTouch x hx y ⟨hY, hy⟩ hxy, hx.2⟩

/-- Membership in a union of boxes in the same normal band separates
into membership in a planar cross section and the actual normal interval. -/
theorem prismUnion_exact {ι : Type*} (S : Finset ι) (B : ι → HalfOpenLatticeBox 3)
    (i : Fin 3) (lo hi : ℤ)
    (hBand : ∀ t ∈ S, (B t).lower i = lo ∧ (B t).upper i = hi) :
    let H := {x : Site 3 | ∃ t ∈ S, ∀ j ≠ i, (B t).lower j ≤ x j ∧ x j < (B t).upper j}
    (∀ x z, Function.update x i z ∈ H ↔ x ∈ H) ∧
      (∀ x, x ∈ S.biUnion (fun t => (B t).finsetCells) ↔ x ∈ H ∧ lo ≤ x i ∧ x i < hi) := by
  intro H
  refine ⟨?_, ?_⟩
  · intro x z
    change (∃ t ∈ S, ∀ j ≠ i, (B t).lower j ≤ Function.update x i z j ∧
      Function.update x i z j < (B t).upper j) ↔
      (∃ t ∈ S, ∀ j ≠ i, (B t).lower j ≤ x j ∧ x j < (B t).upper j)
    constructor
    · rintro ⟨t, ht, hx⟩
      exact ⟨t, ht, fun j hj => by simpa only [Function.update_of_ne hj] using hx j hj⟩
    · rintro ⟨t, ht, hx⟩
      exact ⟨t, ht, fun j hj => by simpa only [Function.update_of_ne hj] using hx j hj⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨t, ht, h⟩ := Finset.mem_biUnion.mp hx
      have hb := ((B t).mem_finsetCells_iff x).mp h
      exact ⟨⟨t, ht, fun j _ => hb j⟩, by simpa only [(hBand t ht).1, (hBand t ht).2] using hb i⟩
    · rintro ⟨⟨t, ht, hx⟩, hz⟩
      refine Finset.mem_biUnion.mpr ⟨t, ht, ((B t).mem_finsetCells_iff x).mpr (fun j => ?_)⟩
      by_cases hj : j = i
      · subst j
        simpa only [(hBand t ht).1, (hBand t ht).2] using hz
      · exact hx j hj

/-- With a unit gap on all other faces, a neighbor outside the
envelope can only cross the literal attached face. -/
theorem HalfOpenLatticeBox.neighbour_mem_or_attachedFace
    (B : HalfOpenLatticeBox 3) (axis : Fin 3) (upperFace : Bool) (O : Set (Site 3))
    (hNested : O ⊆ B.cells)
    (hLower : ∀ y ∈ O, ∀ j, (j ≠ axis ∨ upperFace = true) → B.lower j < y j)
    (hUpper : ∀ y ∈ O, ∀ j, (j ≠ axis ∨ upperFace = false) → y j + 1 < B.upper j)
    {x y : Site 3} (hy : y ∈ O) (hxy : WireGridAdjacent x y) :
    x ∈ B.cells ∨ ((if upperFace then x axis = B.upper axis else x axis + 1 = B.lower axis) ∧
      ∀ j ≠ axis, x j = y j) := by
  obtain ⟨i, hStep, hEq⟩ := hxy
  have hY := hNested hy
  by_cases hx : x ∈ B.cells
  · exact Or.inl hx
  · have hFail : ¬ (B.lower i ≤ x i ∧ x i < B.upper i) := by
      intro hi
      apply hx
      intro j
      by_cases hj : j = i
      · subst j; exact hi
      · rw [hEq j hj]
        exact hY j
    have hi : i = axis := by
      by_contra hn
      have hl := hLower y hy i (Or.inl hn)
      have hu := hUpper y hy i (Or.inl hn)
      rcases hStep with h | h <;> exact hFail ⟨by omega, by omega⟩
    subst i
    refine Or.inr ⟨?_, hEq⟩
    have hyA := hY axis
    cases upperFace
    · have hU := hUpper y hy axis (Or.inr rfl)
      simp only [Bool.false_eq_true, if_false]
      rcases hStep with h | h <;> omega
    · have hL := hLower y hy axis (Or.inr rfl)
      simp only [if_true]
      rcases hStep with h | h <;> omega

end ContinuousRectangleTilings
