import Theorems.RectangleTilingsNetworkCorridorShell
import Theorems.RectangleTilingsPrivateWires

/-!
# Exterior detours for finite protected networks

A connected collar containing all exposed neighbours of a removed
piece preserves connectivity. For a straight corridor this collar is
the actual eight-box annulus. Its only uncovered exit sites lie
in the two literal end windows.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

abbrev RegionPath {A : Type*} (adj : A → A → Prop) (U : Set A) :=
  Relation.ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ adj x y)

def RegionPathConnected {A : Type*} (adj : A → A → Prop) (U : Set A) : Prop :=
  ∀ ⦃x y⦄, x ∈ U → y ∈ U → RegionPath adj U x y

theorem regionPath_mono {A : Type*} {adj : A → A → Prop} {U V : Set A} {x y : A}
    (h : RegionPath adj U x y) (hUV : U ⊆ V) : RegionPath adj V x y :=
  h.mono fun _ _ hstep => ⟨hUV hstep.1, hUV hstep.2.1, hstep.2.2⟩

theorem regionPathConnected_sdiff_of_collar {A : Type*} {adj : A → A → Prop}
    {ambient obstacle collar : Set A} (hsymm : Symmetric adj)
    (hamb : RegionPathConnected adj ambient) (hcollar : RegionPathConnected adj collar)
    (hne : collar.Nonempty) (hsub : collar ⊆ ambient \ obstacle)
    (hfrontier : ∀ ⦃x y⦄, x ∈ ambient \ obstacle → y ∈ ambient → y ∈ obstacle →
      adj x y → x ∈ collar) :
    RegionPathConnected adj (ambient \ obstacle) := by
  classical
  obtain ⟨anchor, hanchor⟩ := hne
  let f (x : A) := if x ∈ obstacle then anchor else x
  have hstep (x y : A) (h : x ∈ ambient ∧ y ∈ ambient ∧ adj x y) :
      RegionPath adj (ambient \ obstacle) (f x) (f y) := by
    by_cases hx : x ∈ obstacle <;> by_cases hy : y ∈ obstacle
    · simp only [f, if_pos hx, if_pos hy]
      exact .refl
    · simp only [f, if_pos hx, if_neg hy]
      exact regionPath_mono (hcollar hanchor (hfrontier ⟨h.2.1, hy⟩ h.1 hx (hsymm h.2.2))) hsub
    · simp only [f, if_neg hx, if_pos hy]
      exact regionPath_mono (hcollar (hfrontier ⟨h.1, hx⟩ h.2.1 hy h.2.2) hanchor) hsub
    · simp only [f, if_neg hx, if_neg hy]
      exact .single ⟨⟨h.1, hx⟩, ⟨h.2.1, hy⟩, h.2.2⟩
  have hlift {x y : A} (h : RegionPath adj ambient x y) :
      RegionPath adj (ambient \ obstacle) (f x) (f y) := by
    induction h with
    | refl => exact .refl
    | tail _ hEdge ih => exact ih.trans (hstep _ _ hEdge)
  intro x y hx hy
  simpa only [f, if_neg hx.2, if_neg hy.2] using hlift (hamb hx.1 hy.1)

private theorem rectangular_face_segment (B : HalfOpenLatticeBox 3) (p : Site 3) (i : Fin 3)
    (hother : ∀ j ≠ i, B.lower j ≤ p j ∧ p j < B.upper j) {a b : ℤ}
    (ha : B.lower i ≤ a) (hb : b < B.upper i) (hab : a ≤ b) :
    RegionPath WireGridAdjacent B.cells (Function.update p i a) (Function.update p i b) := by
  have hmem (t : ℤ) (ht : a ≤ t) (ht' : t ≤ b) : Function.update p i t ∈ B.cells := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using And.intro (ha.trans ht) (lt_of_le_of_lt ht' hb)
    · simpa only [Function.update_of_ne hj] using hother j hj
  apply Int.leInduction (m := a) (motive := fun t _ => t ≤ b →
    RegionPath WireGridAdjacent B.cells (Function.update p i a) (Function.update p i t)) ?_ ?_ b hab le_rfl
  · exact fun _ => .refl
  · intro t hat ih htb
    have hadj : WireGridAdjacent (Function.update p i t) (Function.update p i (t + 1)) := by
      refine ⟨i, Or.inl (by simp), fun j hj => ?_⟩
      simp only [Function.update_of_ne hj]
    exact (ih (by omega)).tail ⟨hmem t hat (by omega), hmem (t + 1) (by omega) htb, hadj⟩

private theorem rectangular_change_coordinate (B : HalfOpenLatticeBox 3) {p : Site 3}
    (hp : p ∈ B.cells) (i : Fin 3) (t : ℤ) (ht : B.lower i ≤ t ∧ t < B.upper i) :
    RegionPath WireGridAdjacent B.cells p (Function.update p i t) := by
  have he : Function.update p i (p i) = p := Function.update_eq_self i p
  rcases le_total (p i) t with h | h
  · simpa only [he] using rectangular_face_segment B p i (fun j _ => hp j) (hp i).1 ht.2 h
  · have h' := rectangular_face_segment B p i (fun j _ => hp j) ht.1 (hp i).2 h
    have hrev : RegionPath WireGridAdjacent B.cells (Function.update p i (p i)) (Function.update p i t) :=
      Relation.ReflTransGen.symmetric (fun _ _ he' => ⟨he'.2.1, he'.1, he'.2.2.symm⟩) h'
    simpa only [he] using hrev

theorem HalfOpenLatticeBox.facePathConnected (B : HalfOpenLatticeBox 3) :
    RegionPathConnected WireGridAdjacent B.cells := by
  intro p q hp hq
  let p₁ := Function.update p 0 (q 0)
  let p₂ := Function.update p₁ 1 (q 1)
  have hmem (u : Site 3) (hu : u ∈ B.cells) (i : Fin 3) :
      Function.update u i (q i) ∈ B.cells := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using hq i
    · simpa only [Function.update_of_ne hj] using hu j
  have h₁ := rectangular_change_coordinate B hp 0 (q 0) (hq 0)
  have h₂ := rectangular_change_coordinate B (hmem p hp 0) 1 (q 1) (hq 1)
  have h₃ := rectangular_change_coordinate B (hmem p₁ (hmem p hp 0) 1) 2 (q 2) (hq 2)
  have he : Function.update p₂ 2 (q 2) = q := by
    funext i
    fin_cases i <;> simp [p₂, p₁]
  exact he ▸ (h₁.trans (h₂.trans h₃))

private theorem literalFace_neighbours_of_ordered {g : ℤ} {A B : HalfOpenLatticeBox 3}
    (hg : 0 < g) (i : Fin 3) (hface : A.upper i = B.lower i)
    (hA : A.lower i < A.upper i) (hB : B.lower i < B.upper i)
    (hw : ∀ j ≠ i, g ≤ min (A.upper j) (B.upper j) - max (A.lower j) (B.lower j)) :
    ∃ p ∈ A.cells, ∃ q ∈ B.cells, WireGridAdjacent p q := by
  let v : Site 3 := fun j => max (A.lower j) (B.lower j)
  let p := Function.update v i (A.upper i - 1)
  let q := Function.update v i (B.lower i)
  have hT (j : Fin 3) (hj : j ≠ i) :
      v j < A.upper j ∧ v j < B.upper j := by
    have h := hw j hj
    change g ≤ min (A.upper j) (B.upper j) - v j at h
    have hmid : v j < min (A.upper j) (B.upper j) := by omega
    exact ⟨lt_of_lt_of_le hmid (min_le_left _ _), lt_of_lt_of_le hmid (min_le_right _ _)⟩
  refine ⟨p, ?_, q, ?_, ⟨i, Or.inl (by simp [p, q, hface]), fun j hj => ?_⟩⟩
  · intro j
    by_cases hj : j = i
    · subst j
      simp only [p, Function.update_self]
      omega
    · simpa only [p, Function.update_of_ne hj] using
        And.intro (le_max_left (A.lower j) (B.lower j)) (hT j hj).1
  · intro j
    by_cases hj : j = i
    · subst j
      simpa only [q, Function.update_self] using And.intro (le_refl (B.lower i)) hB
    · simpa only [q, Function.update_of_ne hj] using
        And.intro (le_max_right (A.lower j) (B.lower j)) (hT j hj).2
  · simp only [p, q, Function.update_of_ne hj]

theorem FatRectangularFaceAdjacent.exists_literalNeighbours {g : ℤ} {A B : HalfOpenLatticeBox 3}
    (h : FatRectangularFaceAdjacent g A B) (hg : 0 < g)
    (hA : ∀ j, A.lower j < A.upper j) (hB : ∀ j, B.lower j < B.upper j) :
    ∃ p ∈ A.cells, ∃ q ∈ B.cells, WireGridAdjacent p q := by
  obtain ⟨i, ha | hb, hw⟩ := h
  · exact literalFace_neighbours_of_ordered hg i ha (hA i) (hB i) hw
  · have hw' (j : Fin 3) (hj : j ≠ i) :=
      (show g ≤ min (B.upper j) (A.upper j) - max (B.lower j) (A.lower j) by
        simpa only [min_comm, max_comm] using hw j hj)
    obtain ⟨q, hq, p, hp, hadj⟩ := literalFace_neighbours_of_ordered hg i hb (hB i) (hA i) hw'
    exact ⟨p, hp, q, hq, hadj.symm⟩

theorem facePath_of_fatBoxPath {I : Type*} (cell : I → HalfOpenLatticeBox 3)
    {g : ℤ} (hg : 0 < g) (hWidth : ∀ i j, (cell i).lower j < (cell i).upper j)
    {a b : I} (hpath : Relation.ReflTransGen (fun i j => FatRectangularFaceAdjacent g (cell i) (cell j)) a b)
    {p q : Site 3} (hp : p ∈ (cell a).cells) (hq : q ∈ (cell b).cells) :
    RegionPath WireGridAdjacent (⋃ i, (cell i).cells) p q := by
  have hsub (i : I) : (cell i).cells ⊆ ⋃ j, (cell j).cells := fun _ h => Set.mem_iUnion.mpr ⟨i, h⟩
  induction hpath generalizing q with
  | refl => exact regionPath_mono ((cell a).facePathConnected hp hq) (hsub a)
  | @tail u v _ hEdge ih =>
    obtain ⟨x, hx, y, hy, hxy⟩ := hEdge.exists_literalNeighbours hg (hWidth u) (hWidth v)
    exact ((ih hx).tail ⟨hsub u hx, hsub v hy, hxy⟩).trans
      (regionPath_mono ((cell v).facePathConnected hy hq) (hsub v))

namespace StraightCorridorShell

variable {outer core : HalfOpenLatticeBox 3} {axis : Fin 3} {g : ℤ}

theorem lateralCollar_eq_iUnion (G : StraightCorridorShell outer core axis g) (hg : 0 ≤ g) :
    outer.cells \ core.cells = ⋃ c : ↥(annularGridChoices outer core), (annularGridCell outer core c.val).cells := by
  ext p
  have hcover := annularGridCells_cover (G.nested hg)
  constructor
  · intro h
    have hp : p ∈ outer.finsetCells \ core.finsetCells := Finset.mem_sdiff.mpr
      ⟨(outer.mem_finsetCells_iff p).mpr h.1, fun hc => h.2 ((core.mem_finsetCells_iff p).mp hc)⟩
    rw [← hcover] at hp
    obtain ⟨c, hc, hp⟩ := Finset.mem_biUnion.mp hp
    exact Set.mem_iUnion.mpr ⟨⟨c, hc⟩, ((annularGridCell outer core c).mem_finsetCells_iff p).mp hp⟩
  · intro h
    obtain ⟨c, hp⟩ := Set.mem_iUnion.mp h
    have hp' : p ∈ outer.finsetCells \ core.finsetCells := hcover ▸ Finset.mem_biUnion.mpr
      ⟨c.val, c.property, ((annularGridCell outer core c.val).mem_finsetCells_iff p).mpr hp⟩
    exact ⟨(outer.mem_finsetCells_iff p).mp (Finset.mem_sdiff.mp hp').1,
      fun hp'' => (Finset.mem_sdiff.mp hp').2 ((core.mem_finsetCells_iff p).mpr hp'')⟩

theorem lateralCollar_connected (G : StraightCorridorShell outer core axis g) (hg : 0 < g) :
    RegionPathConnected WireGridAdjacent (outer.cells \ core.cells) := by
  rw [G.lateralCollar_eq_iUnion hg.le]
  intro p q hp hq
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hp
  obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hq
  exact facePath_of_fatBoxPath _ hg (fun c j => by have h := G.cell_width hg c j; omega)
    (G.subtype_connected hg a b) ha hb

theorem lateralCollar_nonempty (G : StraightCorridorShell outer core axis g) (hg : 0 < g) :
    (outer.cells \ core.cells).Nonempty := by
  rw [G.lateralCollar_eq_iUnion hg.le]
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < (annularGridChoices outer core).card by
    rw [G.choices_card hg]
    decide)
  let r := annularGridCell outer core c
  refine ⟨r.lower, Set.mem_iUnion.mpr ⟨⟨c, hc⟩, fun j => ⟨le_rfl, ?_⟩⟩⟩
  have hj := G.cell_width hg ⟨c, hc⟩ j
  change r.lower j < r.upper j
  change g ≤ r.upper j - r.lower j at hj
  omega

/-- The two axial slices that touch the core from beyond its normal ends. -/
def endSites (outer core : HalfOpenLatticeBox 3) (axis : Fin 3) : Set (Site 3) :=
  {p | (p axis = outer.lower axis - 1 ∨ p axis = outer.upper axis) ∧
    ∀ j ≠ axis, core.lower j ≤ p j ∧ p j < core.upper j}

theorem neighbour_mem_collar_or_end (G : StraightCorridorShell outer core axis g) (hg : 0 < g)
    {x y : Site 3} (hx : x ∉ core.cells) (hy : y ∈ core.cells) (hxy : WireGridAdjacent x y) :
    x ∈ outer.cells \ core.cells ∨ x ∈ endSites outer core axis := by
  obtain ⟨i, hi, ht⟩ := hxy
  by_cases hxo : x ∈ outer.cells
  · exact Or.inl ⟨hxo, hx⟩
  · have hyOuter : y ∈ outer.cells := by
      intro j
      obtain ⟨hlo, _, hhi⟩ := G.nested hg.le j
      exact ⟨hlo.trans (hy j).1, lt_of_lt_of_le (hy j).2 hhi⟩
    have hFail : ¬ (outer.lower i ≤ x i ∧ x i < outer.upper i) := by
      intro hI
      apply hxo
      intro j
      by_cases hj : j = i
      · simpa only [hj] using hI
      · simpa only [ht j hj] using hyOuter j
    have heq : i = axis := by
      by_contra hne
      have hlo := G.transverse i hne (some false)
      have hhi := G.transverse i hne (some true)
      simp only [annularGridInterval] at hlo hhi
      have h := hy i
      rcases hi with hi | hi <;> exact hFail ⟨by omega, by omega⟩
    subst i
    right
    refine ⟨?_, fun j hj => by simpa only [ht j hj] using hy j⟩
    have h := hyOuter axis
    rcases hi with hi | hi <;> omega

/-- Remove an actual interior tube whose touching end sites are already
unavailable. All detours remain in its literal eight-box lateral collar. -/
theorem ambient_sdiff_core_connected (G : StraightCorridorShell outer core axis g) (hg : 0 < g)
    {ambient : Set (Site 3)} (hambient : RegionPathConnected WireGridAdjacent ambient)
    (hLateral : outer.cells \ core.cells ⊆ ambient)
    (hEnd : Disjoint ambient (endSites outer core axis)) :
    RegionPathConnected WireGridAdjacent (ambient \ core.cells) := by
  apply regionPathConnected_sdiff_of_collar (fun _ _ h => h.symm) hambient
    (G.lateralCollar_connected hg) (G.lateralCollar_nonempty hg)
    (fun _ h => ⟨hLateral h, h.2⟩)
  intro x y hx _ hy hxy
  exact (G.neighbour_mem_collar_or_end hg hx.2 hy hxy).resolve_right
    (fun he => Set.disjoint_left.mp hEnd hx.1 he)

theorem ambient_sdiff_finite_cores_connected {E : Type*} (S : Finset E)
    (outer core : E → HalfOpenLatticeBox 3) (axis : E → Fin 3) (g : E → ℤ)
    (G : ∀ e ∈ S, StraightCorridorShell (outer e) (core e) (axis e) (g e))
    (hg : ∀ e ∈ S, 0 < g e) {ambient : Set (Site 3)}
    (hAmbient : RegionPathConnected WireGridAdjacent ambient)
    (hLateral : ∀ e ∈ S, (outer e).cells \ (core e).cells ⊆ ambient)
    (hEnd : ∀ e ∈ S, Disjoint ambient (endSites (outer e) (core e) (axis e)))
    (hSeparation : ∀ e ∈ S, ∀ f ∈ S, e ≠ f →
      Disjoint ((outer e).cells \ (core e).cells) (core f).cells) :
    RegionPathConnected WireGridAdjacent (ambient \ {u | ∃ e ∈ S, u ∈ (core e).cells}) := by
  classical
  have hpass (J : Finset E) (hJ : J ⊆ S) :
      RegionPathConnected WireGridAdjacent (ambient \ {u | ∃ e ∈ J, u ∈ (core e).cells}) := by
    induction J using Finset.induction_on with
    | empty => simpa using hAmbient
    | @insert e J he ih =>
      have heS := hJ (Finset.mem_insert_self e J)
      have hJS : J ⊆ S := fun _ hf => hJ (Finset.mem_insert_of_mem hf)
      have hEq : ambient \ {u | ∃ f ∈ insert e J, u ∈ (core f).cells} =
          (ambient \ {u | ∃ f ∈ J, u ∈ (core f).cells}) \ (core e).cells := by
        ext u
        simp only [Set.mem_diff, Set.mem_setOf_eq, Finset.mem_insert]
        constructor
        · rintro ⟨ha, hn⟩
          exact ⟨⟨ha, fun ⟨f, hf, hu⟩ => hn ⟨f, Or.inr hf, hu⟩⟩,
            fun hu => hn ⟨e, Or.inl rfl, hu⟩⟩
        · rintro ⟨⟨ha, hn⟩, hu⟩
          refine ⟨ha, ?_⟩
          rintro ⟨f, rfl | hf, hfu⟩
          · exact hu hfu
          · exact hn ⟨f, hf, hfu⟩
      rw [hEq]
      apply (G e heS).ambient_sdiff_core_connected (hg e heS) (ih hJS) ?_
        ((hEnd e heS).mono_left (fun _ h => h.1))
      intro u hu
      refine ⟨hLateral e heS hu, ?_⟩
      rintro ⟨f, hf, hfu⟩
      have hef : e ≠ f := fun h => he (h.symm ▸ hf)
      exact Set.disjoint_left.mp (hSeparation e heS f (hJS hf) hef) hu hfu
  exact hpass S (Finset.Subset.refl _)

end StraightCorridorShell

end ContinuousRectangleTilings

