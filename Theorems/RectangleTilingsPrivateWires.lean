import Theorems.RectangleTilingsChargeStretching
import Mathlib.Data.Int.Interval
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

/-!
# Disjoint private wires in a three-dimensional grid

Keep endpoint columns in the plane `y = 0`. Each wire takes one step into
`y = 1` at its private connection height, where its horizontal segment
can pass over any foreign column label.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- Coordinates in the local wiring chart. -/
def wireSite (x y z : ℤ) : Site 3 := ![x, y, z]

@[simp] theorem wireSite_x (x y z : ℤ) : wireSite x y z 0 = x := rfl
@[simp] theorem wireSite_y (x y z : ℤ) : wireSite x y z 1 = y := rfl
@[simp] theorem wireSite_z (x y z : ℤ) : wireSite x y z 2 = z := rfl

private theorem wireSite_coords (p : Site 3) : wireSite (p 0) (p 1) (p 2) = p := by
  funext i
  fin_cases i <;> rfl

/-- A finite column in the reserved plane `y = 0`. -/
def privateWireColumn (x bottom top : ℤ) : Finset (Site 3) :=
  (Finset.Icc bottom top).image (fun z => wireSite x 0 z)

@[simp] theorem mem_privateWireColumn (x bottom top : ℤ) (p : Site 3) :
    p ∈ privateWireColumn x bottom top ↔
      p 0 = x ∧ p 1 = 0 ∧ bottom ≤ p 2 ∧ p 2 ≤ top := by
  unfold privateWireColumn
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨rfl, rfl, (Finset.mem_Icc.mp hz).1, (Finset.mem_Icc.mp hz).2⟩
  · rintro ⟨hx, hy, hlo, hhi⟩
    refine ⟨p 2, Finset.mem_Icc.mpr ⟨hlo, hhi⟩, ?_⟩
    rw [← hx, ← hy, wireSite_coords]

private def privateWireBridge (x x' z : ℤ) : Finset (Site 3) :=
  (Finset.Icc (min x x') (max x x')).image (fun t => wireSite t 1 z)

private theorem mem_privateWireBridge (x x' z : ℤ) (p : Site 3) :
    p ∈ privateWireBridge x x' z ↔
      p 1 = 1 ∧ p 2 = z ∧ min x x' ≤ p 0 ∧ p 0 ≤ max x x' := by
  unfold privateWireBridge
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨rfl, rfl, (Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2⟩
  · rintro ⟨hy, hz, hlo, hhi⟩
    refine ⟨p 0, Finset.mem_Icc.mpr ⟨hlo, hhi⟩, ?_⟩
    rw [← hy, ← hz, wireSite_coords]

structure PrivateWireSpec where
  sourceLabel : ℤ
  targetLabel : ℤ
  sourceHeight : ℤ
  targetHeight : ℤ
  level : ℤ

namespace PrivateWireSpec

def source (W : PrivateWireSpec) : Site 3 := wireSite W.sourceLabel 0 W.sourceHeight

def target (W : PrivateWireSpec) : Site 3 := wireSite W.targetLabel 0 W.targetHeight

theorem source_ne_target (W : PrivateWireSpec) (h : W.sourceLabel ≠ W.targetLabel) :
    W.source ≠ W.target := fun he => h (congrFun he 0)

def endpointLabels (W : PrivateWireSpec) : Finset ℤ := {W.sourceLabel, W.targetLabel}

def gridCells (W : PrivateWireSpec) : Finset (Site 3) :=
  privateWireColumn W.sourceLabel (min W.sourceHeight W.level) (max W.sourceHeight W.level) ∪
  privateWireColumn W.targetLabel (min W.targetHeight W.level) (max W.targetHeight W.level) ∪
  privateWireBridge W.sourceLabel W.targetLabel W.level

/-- Cells at `y = 0` are exactly the two literal columns. All cells at
`y = 1` are in the one protected connection plane. Either terminal
may be above or below the connection plane. -/
theorem mem_gridCells (W : PrivateWireSpec) (p : Site 3) :
    p ∈ W.gridCells ↔
      (p 1 = 0 ∧ ((p 0 = W.sourceLabel ∧ min W.sourceHeight W.level ≤ p 2 ∧
          p 2 ≤ max W.sourceHeight W.level) ∨
        (p 0 = W.targetLabel ∧ min W.targetHeight W.level ≤ p 2 ∧
          p 2 ≤ max W.targetHeight W.level))) ∨
      (p 1 = 1 ∧ p 2 = W.level ∧ min W.sourceLabel W.targetLabel ≤ p 0 ∧
        p 0 ≤ max W.sourceLabel W.targetLabel) := by
  simp only [gridCells, Finset.mem_union, mem_privateWireColumn, mem_privateWireBridge]
  tauto

theorem source_mem_gridCells (W : PrivateWireSpec) :
    W.source ∈ W.gridCells := by
  apply (W.mem_gridCells W.source).mpr
  exact Or.inl ⟨rfl, Or.inl ⟨rfl, min_le_left _ _, le_max_left _ _⟩⟩

theorem target_mem_gridCells (W : PrivateWireSpec) :
    W.target ∈ W.gridCells := by
  apply (W.mem_gridCells W.target).mpr
  exact Or.inl ⟨rfl, Or.inr ⟨rfl, min_le_left _ _, le_max_left _ _⟩⟩

/-- No part of the wire meets the infinite column at any foreign label. -/
theorem avoids_foreign_column (W : PrivateWireSpec) {x : ℤ} (hx : x ∉ W.endpointLabels) :
    Disjoint (W.gridCells : Set (Site 3)) {p | p 0 = x ∧ p 1 = 0} := by
  apply Set.disjoint_left.mpr
  intro p hp hpx
  rcases (W.mem_gridCells p).mp hp with ⟨_, hs | ht⟩ | ⟨hy, _⟩
  · exact hx (by simp [endpointLabels, ← hpx.1, hs.1])
  · exact hx (by simp [endpointLabels, ← hpx.1, ht.1])
  · have hzero := hpx.2
    omega

theorem gridCells_disjoint {W V : PrivateWireSpec}
    (hx : Disjoint W.endpointLabels V.endpointLabels) (hz : W.level ≠ V.level) :
    Disjoint W.gridCells V.gridCells := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  rcases (W.mem_gridCells p).mp hp with ⟨hp0, hp⟩ | ⟨hp1, hpz, _⟩
  · rcases (V.mem_gridCells p).mp hq with ⟨_, hq⟩ | ⟨hq1, _⟩
    · have hp' : p 0 ∈ W.endpointLabels := by
        rcases hp with h | h <;> simp [endpointLabels, h.1]
      have hq' : p 0 ∈ V.endpointLabels := by
        rcases hq with h | h <;> simp [endpointLabels, h.1]
      exact Finset.disjoint_left.mp hx hp' hq'
    · omega
  · rcases (V.mem_gridCells p).mp hq with ⟨hq0, _⟩ | ⟨_, hqz, _⟩
    · omega
    · exact hz (hpz.symm.trans hqz)

/-- A half-open finite box enclosing the entire literal wire. -/
def enclosure (W : PrivateWireSpec) : HalfOpenLatticeBox 3 :=
  ⟨wireSite (min W.sourceLabel W.targetLabel) 0 (min (min W.sourceHeight W.targetHeight) W.level),
    wireSite (max W.sourceLabel W.targetLabel + 1) 2 (max (max W.sourceHeight W.targetHeight) W.level + 1)⟩

theorem gridCells_subset_enclosure (W : PrivateWireSpec) :
    (W.gridCells : Set (Site 3)) ⊆ W.enclosure.cells := by
  intro p hp i
  have hbounds : min W.sourceLabel W.targetLabel ≤ p 0 ∧
      p 0 ≤ max W.sourceLabel W.targetLabel ∧ (p 1 = 0 ∨ p 1 = 1) ∧
      min (min W.sourceHeight W.targetHeight) W.level ≤ p 2 ∧
      p 2 ≤ max (max W.sourceHeight W.targetHeight) W.level := by
    rcases (W.mem_gridCells p).mp hp with ⟨hy, h | h⟩ | ⟨hy, hz, hxlo, hxhi⟩ <;> omega
  fin_cases i
  · change min W.sourceLabel W.targetLabel ≤ p 0 ∧ p 0 < max W.sourceLabel W.targetLabel + 1
    omega
  · change 0 ≤ p 1 ∧ p 1 < 2
    omega
  · change min (min W.sourceHeight W.targetHeight) W.level ≤ p 2 ∧
      p 2 < max (max W.sourceHeight W.targetHeight) W.level + 1
    omega

end PrivateWireSpec

/-- Unit face adjacency in the wiring grid. -/
def WireGridAdjacent (p q : Site 3) : Prop :=
  ∃ i, (p i + 1 = q i ∨ q i + 1 = p i) ∧ ∀ j ≠ i, p j = q j

theorem WireGridAdjacent.symm {p q : Site 3} (h : WireGridAdjacent p q) : WireGridAdjacent q p := by
  obtain ⟨i, hi, hj⟩ := h
  exact ⟨i, hi.symm, fun j hji => (hj j hji).symm⟩

private theorem wireSite_adjacent_x (x y z : ℤ) :
    WireGridAdjacent (wireSite x y z) (wireSite (x + 1) y z) := by
  refine ⟨0, Or.inl rfl, ?_⟩
  intro j hj
  fin_cases j <;> simp at *

private theorem wireSite_adjacent_y (x y z : ℤ) :
    WireGridAdjacent (wireSite x y z) (wireSite x (y + 1) z) := by
  refine ⟨1, Or.inl rfl, ?_⟩
  intro j hj
  fin_cases j <;> simp at *

private theorem wireSite_adjacent_z (x y z : ℤ) :
    WireGridAdjacent (wireSite x y z) (wireSite x y (z + 1)) := by
  refine ⟨2, Or.inl rfl, ?_⟩
  intro j hj
  fin_cases j <;> simp at *

/-- All steps of a path stay in the indicated finite set and cross unit faces. -/
abbrev WireGridPath (U : Finset (Site 3)) (p q : Site 3) : Prop :=
  Relation.ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ WireGridAdjacent x y) p q

theorem wireGridPath_symm {U : Finset (Site 3)} {p q : Site 3} (h : WireGridPath U p q) :
    WireGridPath U q p :=
  Relation.ReflTransGen.symmetric (fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩) h

private theorem wireGridPath_along_line_of_le (U : Finset (Site 3)) (line : ℤ → Site 3)
    (hstep : ∀ t, WireGridAdjacent (line t) (line (t+1)))
    (a b : ℤ) (hab : a ≤ b) (hmem : ∀ t, a ≤ t → t ≤ b → line t ∈ U) :
    WireGridPath U (line a) (line b) := by
  apply Int.leInduction (m := a) (motive := fun t _ => t ≤ b → WireGridPath U (line a) (line t))
    ?_ ?_ b hab le_rfl
  · intro _
    exact Relation.ReflTransGen.refl
  · intro t hle ih htb
    exact (ih (by omega)).tail ⟨hmem t hle (by omega), hmem (t+1) (by omega) htb, hstep t⟩

private theorem wireGridPath_along_line (U : Finset (Site 3)) (line : ℤ → Site 3)
    (hstep : ∀ t, WireGridAdjacent (line t) (line (t+1))) (lo hi a b : ℤ)
    (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi)
    (hmem : ∀ t, lo ≤ t → t ≤ hi → line t ∈ U) : WireGridPath U (line a) (line b) := by
  rcases le_total a b with h | h
  · exact wireGridPath_along_line_of_le U line hstep a b h
      (fun _ hta htb => hmem _ (ha.1.trans hta) (htb.trans hb.2))
  · exact wireGridPath_symm (wireGridPath_along_line_of_le U line hstep b a h
      (fun _ htb hta => hmem _ (hb.1.trans htb) (hta.trans ha.2)))

namespace PrivateWireSpec

/-- Every cell is joined to the exact source by a face path inside the wire. -/
theorem path_from_source (W : PrivateWireSpec)
    {p : Site 3} (hp : p ∈ W.gridCells) : WireGridPath W.gridCells W.source p := by
  let left (t : ℤ) := wireSite W.sourceLabel 0 t
  let right (t : ℤ) := wireSite W.targetLabel 0 t
  let bridge (t : ℤ) := wireSite t 1 W.level
  have hleft (t : ℤ) (hlo : min W.sourceHeight W.level ≤ t) (hhi : t ≤ max W.sourceHeight W.level) :
      left t ∈ W.gridCells := (W.mem_gridCells _).mpr (Or.inl ⟨rfl, Or.inl ⟨rfl, hlo, hhi⟩⟩)
  have hright (t : ℤ) (hlo : min W.targetHeight W.level ≤ t) (hhi : t ≤ max W.targetHeight W.level) :
      right t ∈ W.gridCells := (W.mem_gridCells _).mpr (Or.inl ⟨rfl, Or.inr ⟨rfl, hlo, hhi⟩⟩)
  have hbridge (t : ℤ) (hlo : min W.sourceLabel W.targetLabel ≤ t)
      (hhi : t ≤ max W.sourceLabel W.targetLabel) : bridge t ∈ W.gridCells :=
    (W.mem_gridCells _).mpr (Or.inr ⟨rfl, rfl, hlo, hhi⟩)
  have hleftPath (t : ℤ) (hlo : min W.sourceHeight W.level ≤ t) (hhi : t ≤ max W.sourceHeight W.level) :
      WireGridPath W.gridCells W.source (left t) :=
    wireGridPath_along_line W.gridCells left (wireSite_adjacent_z _ _)
      _ _ W.sourceHeight t ⟨min_le_left _ _, le_max_left _ _⟩ ⟨hlo, hhi⟩ hleft
  have hentry : WireGridPath W.gridCells (left W.level) (bridge W.sourceLabel) :=
    Relation.ReflTransGen.single ⟨hleft _ (min_le_right _ _) (le_max_right _ _),
      hbridge _ (min_le_left _ _) (le_max_left _ _),
      wireSite_adjacent_y W.sourceLabel 0 W.level⟩
  have hbridgePath (t : ℤ) (hlo : min W.sourceLabel W.targetLabel ≤ t)
      (hhi : t ≤ max W.sourceLabel W.targetLabel) : WireGridPath W.gridCells W.source (bridge t) :=
    ((hleftPath _ (min_le_right _ _) (le_max_right _ _)).trans hentry).trans
      (wireGridPath_along_line W.gridCells bridge (fun x => wireSite_adjacent_x x _ _)
        _ _ W.sourceLabel t ⟨min_le_left _ _, le_max_left _ _⟩ ⟨hlo, hhi⟩ hbridge)
  have hexit : WireGridPath W.gridCells (bridge W.targetLabel) (right W.level) :=
    Relation.ReflTransGen.single ⟨hbridge _ (min_le_right _ _) (le_max_right _ _),
      hright _ (min_le_right _ _) (le_max_right _ _), (wireSite_adjacent_y W.targetLabel 0 W.level).symm⟩
  rcases (W.mem_gridCells p).mp hp with ⟨hy, h | h⟩ | ⟨hy, hz, hlo, hhi⟩
  · have he : left (p 2) = p := by simpa [left, h.1, hy] using wireSite_coords p
    rw [← he]
    exact hleftPath _ h.2.1 h.2.2
  · have he : right (p 2) = p := by simpa [right, h.1, hy] using wireSite_coords p
    rw [← he]
    exact ((hbridgePath _ (min_le_right _ _) (le_max_right _ _)).trans hexit).trans
      (wireGridPath_along_line W.gridCells right (wireSite_adjacent_z _ _)
        _ _ W.level (p 2) ⟨min_le_right _ _, le_max_right _ _⟩ h.2 hright)
  · have he : bridge (p 0) = p := by simpa [bridge, hy, hz] using wireSite_coords p
    rw [← he]
    exact hbridgePath _ hlo hhi

theorem path_source_target (W : PrivateWireSpec) :
    WireGridPath W.gridCells W.source W.target :=
  W.path_from_source W.target_mem_gridCells

theorem gridCells_connected (W : PrivateWireSpec)
    {p q : Site 3} (hp : p ∈ W.gridCells) (hq : q ∈ W.gridCells) :
    WireGridPath W.gridCells p q :=
  (wireGridPath_symm (W.path_from_source hp)).trans (W.path_from_source hq)

end PrivateWireSpec

/-- Disjoint endpoint labels and distinct private levels suffice for any
finite list of wires. Their literal heights may differ. -/
theorem privateWires_pairwiseDisjoint {ι : Type*} (T : Finset ι) (W : ι → PrivateWireSpec)
    (hx : (T : Set ι).PairwiseDisjoint (fun r => (W r).endpointLabels))
    (hz : (T : Set ι).InjOn (fun r => (W r).level)) :
    (T : Set ι).PairwiseDisjoint (fun r => (W r).gridCells) := by
  intro r hr s hs hrs
  exact PrivateWireSpec.gridCells_disjoint (hx hr hs hrs) (fun he => hrs (hz hr hs he))

/-- A single shared room with the specified inclusive bounds on labels
and literal heights. -/
def privateWireRoom (left right bottom top : ℤ) : HalfOpenLatticeBox 3 :=
  ⟨wireSite left 0 bottom, wireSite (right + 1) 2 (top + 1)⟩

theorem PrivateWireSpec.gridCells_subset_room (W : PrivateWireSpec)
    (left right bottom top : ℤ)
    (hleft : left ≤ W.sourceLabel ∧ left ≤ W.targetLabel)
    (hright : W.sourceLabel ≤ right ∧ W.targetLabel ≤ right)
    (hbottom : bottom ≤ W.sourceHeight ∧ bottom ≤ W.targetHeight ∧ bottom ≤ W.level)
    (htop : W.sourceHeight ≤ top ∧ W.targetHeight ≤ top ∧ W.level ≤ top) :
    (W.gridCells : Set (Site 3)) ⊆ (privateWireRoom left right bottom top).cells := by
  intro p hp i
  have hi := W.gridCells_subset_enclosure hp i
  fin_cases i <;> simp [PrivateWireSpec.enclosure, privateWireRoom] at hi ⊢ <;> omega

/-- The actual half-open block for one abstract grid cell under an
arbitrary strictly monotone, possibly nonuniform coordinate mesh. -/
def wireGridBlock (φ : Fin 3 → ℤ → ℤ) (p : Site 3) : HalfOpenLatticeBox 3 :=
  stretchedLatticeBox φ ⟨p, fun i => p i + 1⟩

theorem wireGridBlock_side_lowerBound (φ : Fin 3 → ℤ → ℤ) (fat : ℤ)
    (hfat : ∀ i t, fat ≤ φ i (t + 1) - φ i t) (p : Site 3) (i : Fin 3) :
    fat ≤ (wireGridBlock φ p).upper i - (wireGridBlock φ p).lower i :=
  hfat i (p i)

theorem wireGridBlock_lower_mem (φ : Fin 3 → ℤ → ℤ)
    (hmono : ∀ i, StrictMono (φ i)) (p : Site 3) :
    (wireGridBlock φ p).lower ∈ (wireGridBlock φ p).cells :=
  fun i => ⟨le_rfl, hmono i (show p i < p i + 1 by omega)⟩

theorem wireGridBlock_cells_disjoint (φ : Fin 3 → ℤ → ℤ)
    (hmono : ∀ i, StrictMono (φ i)) {p q : Site 3} (hpq : p ≠ q) :
    Disjoint (wireGridBlock φ p).cells (wireGridBlock φ q).cells := by
  have h : ∃ i, p i ≠ q i := by
    by_contra! h
    exact hpq (funext h)
  obtain ⟨i, hi⟩ := h
  apply Set.disjoint_left.mpr
  intro u hp hq
  have hp' : φ i (p i) ≤ u i ∧ u i < φ i (p i + 1) := hp i
  have hq' : φ i (q i) ≤ u i ∧ u i < φ i (q i + 1) := hq i
  rcases lt_or_gt_of_ne hi with hlt | hlt
  · have he := (hmono i).monotone (show p i + 1 ≤ q i by omega)
    omega
  · have he := (hmono i).monotone (show q i + 1 ≤ p i by omega)
    omega

theorem wireGridBlock_cells_subset_stretched (φ : Fin 3 → ℤ → ℤ)
    (hmono : ∀ i, StrictMono (φ i)) {B : HalfOpenLatticeBox 3} {p : Site 3}
    (hp : p ∈ B.cells) : (wireGridBlock φ p).cells ⊆ (stretchedLatticeBox φ B).cells := by
  intro u hu i
  have hu' : φ i (p i) ≤ u i ∧ u i < φ i (p i + 1) := hu i
  have hl := (hmono i).monotone (hp i).1
  have hhi := (hp i).2
  have hh := (hmono i).monotone (show p i + 1 ≤ B.upper i by omega)
  exact ⟨hl.trans hu'.1, hu'.2.trans_le hh⟩

/-- The closures of the two half-open boxes have one common full face,
with positive widths in all transverse intervals. -/
def WireBlocksAdjacent (A B : HalfOpenLatticeBox 3) : Prop :=
  ∃ i, (A.upper i = B.lower i ∨ B.upper i = A.lower i) ∧
    ∀ j ≠ i, A.lower j = B.lower j ∧ A.upper j = B.upper j ∧ A.lower j < A.upper j

theorem wireGridBlock_adjacent (φ : Fin 3 → ℤ → ℤ)
    (hmono : ∀ i, StrictMono (φ i)) {p q : Site 3} (h : WireGridAdjacent p q) :
    WireBlocksAdjacent (wireGridBlock φ p) (wireGridBlock φ q) := by
  obtain ⟨i, hi, hij⟩ := h
  refine ⟨i, hi.imp (congrArg (φ i)) (congrArg (φ i)), ?_⟩
  intro j hj
  have he := hij j hj
  exact ⟨congrArg (φ j) he, congrArg (fun t => φ j (t + 1)) he,
    hmono j (show p j < p j + 1 by omega)⟩

def wireGridBlockSet (φ : Fin 3 → ℤ → ℤ) (U : Finset (Site 3)) :
    Set (HalfOpenLatticeBox 3) :=
  {B | ∃ p ∈ U, wireGridBlock φ p = B}

abbrev WireBlockPath (B : Set (HalfOpenLatticeBox 3)) (P Q : HalfOpenLatticeBox 3) : Prop :=
  Relation.ReflTransGen (fun U V => U ∈ B ∧ V ∈ B ∧ WireBlocksAdjacent U V) P Q

theorem wireGridPath_lift (φ : Fin 3 → ℤ → ℤ) (hmono : ∀ i, StrictMono (φ i))
    {U : Finset (Site 3)} {p q : Site 3} (h : WireGridPath U p q) :
    WireBlockPath (wireGridBlockSet φ U) (wireGridBlock φ p) (wireGridBlock φ q) :=
  Relation.ReflTransGen.lift (wireGridBlock φ)
    (fun p q hpq => ⟨⟨p, hpq.1, rfl⟩, ⟨q, hpq.2.1, rfl⟩,
      wireGridBlock_adjacent φ hmono hpq.2.2⟩) h

def wireGridLiftCells (φ : Fin 3 → ℤ → ℤ) (U : Finset (Site 3)) : Finset (Site 3) :=
  U.biUnion fun p => (wireGridBlock φ p).finsetCells

theorem wireGridLiftCells_disjoint (φ : Fin 3 → ℤ → ℤ) (hmono : ∀ i, StrictMono (φ i))
    {U V : Finset (Site 3)} (hdisj : Disjoint U V) :
    Disjoint (wireGridLiftCells φ U) (wireGridLiftCells φ V) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨p, hp, hpu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨q, hq, hqu⟩ := Finset.mem_biUnion.mp hv
  have hpq : p ≠ q := by
    rintro rfl
    exact Finset.disjoint_left.mp hdisj hp hq
  exact Set.disjoint_left.mp (wireGridBlock_cells_disjoint φ hmono hpq)
    ((HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp hpu)
    ((HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp hqu)

namespace PrivateWireSpec

/-- Finite union of the actual blocks occupied by a private wire. -/
def liftedCells (W : PrivateWireSpec) (φ : Fin 3 → ℤ → ℤ) : Finset (Site 3) :=
  wireGridLiftCells φ W.gridCells

theorem lifted_endpoint_heights (W : PrivateWireSpec) (φ : Fin 3 → ℤ → ℤ) :
    (wireGridBlock φ W.source).lower 2 = φ 2 W.sourceHeight ∧
    (wireGridBlock φ W.target).lower 2 = φ 2 W.targetHeight :=
  ⟨rfl, rfl⟩

theorem liftedCells_avoids_foreign_column (W : PrivateWireSpec) (φ : Fin 3 → ℤ → ℤ)
    (hmono : ∀ i, StrictMono (φ i)) {x : ℤ} (hx : x ∉ W.endpointLabels) (bottom top : ℤ) :
    Disjoint (W.liftedCells φ) (wireGridLiftCells φ (privateWireColumn x bottom top)) := by
  apply wireGridLiftCells_disjoint φ hmono
  apply Finset.disjoint_left.mpr
  intro p hp hc
  have h := (mem_privateWireColumn x bottom top p).mp hc
  exact Set.disjoint_left.mp (W.avoids_foreign_column hx) hp ⟨h.1, h.2.1⟩

theorem liftedCells_subset_stretched_enclosure (W : PrivateWireSpec) (φ : Fin 3 → ℤ → ℤ)
    (hmono : ∀ i, StrictMono (φ i)) :
    (W.liftedCells φ : Set (Site 3)) ⊆ (stretchedLatticeBox φ W.enclosure).cells := by
  intro u hu
  obtain ⟨p, hp, hu'⟩ := Finset.mem_biUnion.mp hu
  have hp' := W.gridCells_subset_enclosure hp
  exact wireGridBlock_cells_subset_stretched φ hmono hp'
    ((HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp hu')

theorem lifted_path_source_target (W : PrivateWireSpec) (φ : Fin 3 → ℤ → ℤ)
    (hmono : ∀ i, StrictMono (φ i)) :
    WireBlockPath (wireGridBlockSet φ W.gridCells)
      (wireGridBlock φ W.source) (wireGridBlock φ W.target) :=
  wireGridPath_lift φ hmono W.path_source_target

end PrivateWireSpec

/-- Disjoint abstract wires still occupy disjoint sets of lattice sites
after replacing each cell by a fat rectangle. -/
theorem privateWires_liftedCells_pairwiseDisjoint {ι : Type*} (T : Finset ι) (W : ι → PrivateWireSpec)
    (φ : Fin 3 → ℤ → ℤ) (hmono : ∀ i, StrictMono (φ i))
    (hx : (T : Set ι).PairwiseDisjoint (fun r => (W r).endpointLabels))
    (hz : (T : Set ι).InjOn (fun r => (W r).level)) :
    (T : Set ι).PairwiseDisjoint (fun r => (W r).liftedCells φ) := by
  intro r hr s hs hrs
  exact wireGridLiftCells_disjoint φ hmono (privateWires_pairwiseDisjoint T W hx hz hr hs hrs)

end ContinuousRectangleTilings
