import Theorems.RectangleTilingsTerminalEscapes
import Theorems.RectangleTilingsActualCarrierRouting

/-! Actual lattice paths inside the three-box terminal escape. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapes

def cells (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) : Finset (Site 2) :=
  Finset.univ.biUnion (fun k => (piece a T q y k).finsetCells)

def RegionUnitAdjacent {d : ℕ} (U : Finset (Site d)) (u v : Site d) : Prop :=
  u ∈ U ∧ v ∈ U ∧ LatticeUnitAdjacent u v

theorem RegionUnitAdjacent.symm {d : ℕ} (U : Finset (Site d)) : Symmetric (RegionUnitAdjacent U) := by
  intro u v h
  obtain ⟨j, hj, he⟩ := h.2.2
  refine ⟨h.2.1, h.1, j, hj.symm, fun i hi => (he i hi).symm⟩

theorem piece_subset_cells (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) (k : Fin 3) :
    (piece a T q y k).finsetCells ⊆ cells a T q y := by
  intro u hu
  exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hu⟩

theorem path_inside_piece (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) (k : Fin 3)
    {u v : Site 2} (hu : u ∈ (piece a T q y k).finsetCells)
    (hv : v ∈ (piece a T q y k).finsetCells) :
    Relation.ReflTransGen (RegionUnitAdjacent (cells a T q y)) u v := by
  have hp := (piece a T q y k).unit_connected
    (((piece a T q y k).mem_finsetCells_iff u).mp hu)
    (((piece a T q y k).mem_finsetCells_iff v).mp hv)
  apply Relation.ReflTransGen.mono ?_ hp
  intro x z hxz
  exact ⟨piece_subset_cells a T q y k (((piece a T q y k).mem_finsetCells_iff x).mpr hxz.1),
    piece_subset_cells a T q y k (((piece a T q y k).mem_finsetCells_iff z).mpr hxz.2.1), hxz.2.2⟩

/-- Every actual site of the escape is joined to an explicit bridge site
by nearest-neighbor steps inside the literal union. -/
theorem root_path (a : ℕ) (ha : 0 < a) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hT : (a : ℤ) ≤ T.upper 0 - T.lower 0) (u : Site 2) (hu : u ∈ cells a T q y) :
    Relation.ReflTransGen (RegionUnitAdjacent (cells a T q y)) ![T.lower 0, y] u := by
  have hMeet := legs_meet_bridge a ha T q y hT
  have hSource := Finset.mem_inter.mp hMeet.1
  have hTarget := Finset.mem_inter.mp hMeet.2
  obtain ⟨k, _, hu⟩ := Finset.mem_biUnion.mp hu
  fin_cases k
  · exact path_inside_piece a T q y 0 hSource.1 hu
  · exact path_inside_piece a T q y 1 hSource.2 hu
  · exact (path_inside_piece a T q y 1 hSource.2 hTarget.2).trans
      (path_inside_piece a T q y 2 hTarget.1 hu)

theorem unit_connected (a : ℕ) (ha : 0 < a) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hT : (a : ℤ) ≤ T.upper 0 - T.lower 0) (u v : Site 2)
    (hu : u ∈ cells a T q y) (hv : v ∈ cells a T q y) :
    Relation.ReflTransGen (RegionUnitAdjacent (cells a T q y)) u v := by
  exact (Relation.ReflTransGen.symmetric (RegionUnitAdjacent.symm _)
    (root_path a ha T q y hT u hu)).trans (root_path a ha T q y hT v hv)

end ContinuousRectangleTilings.TerminalEscapes
