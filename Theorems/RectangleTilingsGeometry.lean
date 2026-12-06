import Definitions.Def_ContinuousRectangleTilings20261201
import Mathlib.Tactic

set_option autoImplicit false

namespace ContinuousRectangleTilings

variable {d : ℕ} {palette : Finset (Box d)}

/-- An oriented palette box together with its lower lattice corner. -/
structure AnchoredBox (palette : Finset (Box d)) where
  tile : ↥palette
  anchor : Site d

namespace AnchoredBox

/-- The lattice cells of an anchored box, with no rotations permitted. -/
def cells (B : AnchoredBox palette) : Set (Site d) :=
  Set.range (fun o : Offset B.tile.val => B.anchor + offsetVector o)

theorem mem_cells_iff (B : AnchoredBox palette) (z : Site d) :
    z ∈ B.cells ↔ ∃ o : Offset B.tile.val, B.anchor + offsetVector o = z :=
  Iff.rfl

/-- Offset coordinates describe exactly the usual half-open integer box. -/
theorem mem_cells_iff_bounds (B : AnchoredBox palette) (z : Site d) :
    z ∈ B.cells ↔ ∀ i, B.anchor i ≤ z i ∧
      z i < B.anchor i + ((B.tile.val i : ℕ) : ℤ) := by
  constructor
  · rintro ⟨o, rfl⟩ i
    change B.anchor i ≤ B.anchor i + ((o i).val : ℤ) ∧
      B.anchor i + ((o i).val : ℤ) < B.anchor i + ((B.tile.val i : ℕ) : ℤ)
    have hlo : (0 : ℤ) ≤ (o i).val := by exact_mod_cast (Nat.zero_le (o i).val)
    have hhi : ((o i).val : ℤ) < (B.tile.val i : ℕ) := by exact_mod_cast (o i).isLt
    constructor <;> omega
  · intro hz
    have hnonneg (i : Fin d) : 0 ≤ z i - B.anchor i := sub_nonneg.mpr (hz i).1
    let o : Offset B.tile.val := fun i =>
      ⟨(z i - B.anchor i).toNat, by
        have hc : ((z i - B.anchor i).toNat : ℤ) = z i - B.anchor i :=
          Int.toNat_of_nonneg (hnonneg i)
        have hh := (hz i).2
        omega⟩
    refine ⟨o, ?_⟩
    funext i
    change B.anchor i + ((z i - B.anchor i).toNat : ℤ) = z i
    rw [Int.toNat_of_nonneg (hnonneg i)]
    abel

theorem cells_nonempty (B : AnchoredBox palette) : B.cells.Nonempty := by
  let o : Offset B.tile.val := fun i => ⟨0, (B.tile.val i).pos⟩
  exact ⟨B.anchor + offsetVector o, Set.mem_range_self o⟩

end AnchoredBox

/-- Read the type and lower corner of the tile covering a site. -/
def tileAt (x : Site d → TileLabel palette) (u : Site d) : AnchoredBox palette :=
  ⟨(x u).tile, u - offsetVector (x u).offset⟩

/-- The anchored boxes specified by a type-and-offset labeling. -/
def anchoredBoxes (x : Site d → TileLabel palette) : Set (AnchoredBox palette) :=
  Set.range (tileAt x)

/-- The partition viewed as a set of subsets of the lattice. -/
def tileCells (x : Site d → TileLabel palette) : Set (Set (Site d)) :=
  AnchoredBox.cells '' anchoredBoxes x

theorem tileAt_mem_anchoredBoxes (x : Site d → TileLabel palette) (u : Site d) :
    tileAt x u ∈ anchoredBoxes x := Set.mem_range_self u

theorem mem_cells_tileAt (x : Site d → TileLabel palette) (u : Site d) :
    u ∈ (tileAt x u).cells := by
  refine ⟨(x u).offset, ?_⟩
  change u - offsetVector (x u).offset + offsetVector (x u).offset = u
  abel

/-- The local consistency rule labels every site of a generated box with
the same tile type and its exact offset from the common lower corner. -/
theorem IsTiling.label_at_offset {x : Site d → TileLabel palette} (hx : IsTiling x)
    (u : Site d) (v : Offset (x u).tile.val) :
    x ((tileAt x u).anchor + offsetVector v) = ⟨(x u).tile, v⟩ :=
  hx u v

theorem IsTiling.tileAt_offset {x : Site d → TileLabel palette} (hx : IsTiling x)
    (u : Site d) (v : Offset (x u).tile.val) :
    tileAt x ((tileAt x u).anchor + offsetVector v) = tileAt x u := by
  unfold tileAt
  rw [hx u v]
  congr 1
  change u - offsetVector (x u).offset + offsetVector v - offsetVector v =
    u - offsetVector (x u).offset
  abel

/-- A site belonging to any generated box recovers that same anchored box. -/
theorem IsTiling.tileAt_eq_of_mem {x : Site d → TileLabel palette} (hx : IsTiling x)
    {B : AnchoredBox palette} (hB : B ∈ anchoredBoxes x) {u : Site d}
    (hu : u ∈ B.cells) : tileAt x u = B := by
  obtain ⟨v, rfl⟩ := hB
  obtain ⟨o, rfl⟩ := hu
  exact hx.tileAt_offset v o

/-- Every site belongs to exactly one generated anchored box. -/
theorem IsTiling.existsUnique_anchoredBox {x : Site d → TileLabel palette} (hx : IsTiling x)
    (u : Site d) : ∃! B : AnchoredBox palette,
      B ∈ anchoredBoxes x ∧ u ∈ B.cells := by
  refine ⟨tileAt x u, ⟨tileAt_mem_anchoredBoxes x u, mem_cells_tileAt x u⟩, ?_⟩
  intro B hB
  exact (hx.tileAt_eq_of_mem hB.1 hB.2).symm

/-- Distinct generated boxes have no lattice cell in common. -/
theorem IsTiling.pairwiseDisjoint_cells {x : Site d → TileLabel palette} (hx : IsTiling x) :
    Set.PairwiseDisjoint (anchoredBoxes x) AnchoredBox.cells := by
  intro B hB C hC hBC
  apply Set.disjoint_left.mpr
  intro u huB huC
  exact hBC ((hx.tileAt_eq_of_mem hB huB).symm.trans (hx.tileAt_eq_of_mem hC huC))

/-- The generated boxes cover the entire lattice. -/
theorem anchoredBoxes_cover (x : Site d → TileLabel palette) :
    (⋃ B ∈ anchoredBoxes x, B.cells) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro u
  exact Set.mem_iUnion.mpr ⟨tileAt x u,
    Set.mem_iUnion.mpr ⟨tileAt_mem_anchoredBoxes x u, mem_cells_tileAt x u⟩⟩

/-- Type-and-offset local consistency yields an exact translated-box partition. -/
theorem IsTiling.anchoredBox_partition {x : Site d → TileLabel palette} (hx : IsTiling x) :
    Set.PairwiseDisjoint (anchoredBoxes x) AnchoredBox.cells ∧
      (⋃ B ∈ anchoredBoxes x, B.cells) = Set.univ :=
  ⟨hx.pairwiseDisjoint_cells, anchoredBoxes_cover x⟩

theorem IsTiling.cells_injective {x : Site d → TileLabel palette} (hx : IsTiling x) :
    Set.InjOn AnchoredBox.cells (anchoredBoxes x) := by
  intro B hB C hC heq
  obtain ⟨u, hu⟩ := B.cells_nonempty
  have huC : u ∈ C.cells := heq ▸ hu
  exact (hx.tileAt_eq_of_mem hB hu).symm.trans (hx.tileAt_eq_of_mem hC huC)

/-- The geometric cells form a genuine partition even after forgetting their
type-and-anchor representatives. -/
theorem IsTiling.existsUnique_tileCell {x : Site d → TileLabel palette} (hx : IsTiling x)
    (u : Site d) : ∃! S : Set (Site d), S ∈ tileCells x ∧ u ∈ S := by
  refine ⟨(tileAt x u).cells, ?_, ?_⟩
  · exact ⟨⟨tileAt x u, tileAt_mem_anchoredBoxes x u, rfl⟩, mem_cells_tileAt x u⟩
  · rintro S ⟨⟨B, hB, rfl⟩, hu⟩
    exact congrArg AnchoredBox.cells (hx.tileAt_eq_of_mem hB hu).symm

theorem tileCells_nonempty_members (x : Site d → TileLabel palette)
    {S : Set (Site d)} (hS : S ∈ tileCells x) : S.Nonempty := by
  obtain ⟨B, _, rfl⟩ := hS
  exact B.cells_nonempty

end ContinuousRectangleTilings
