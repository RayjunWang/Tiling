import Theorems.RectangleTilingsTerminalEscapeConnectivity
import Theorems.RectangleTilingsNetworkExteriorDetours

/-!
# Fat-face connectivity from actual paths in an aligned box partition

The partition need not conform across entire faces. Common endpoint
phases make every nonempty transverse overlap at least one mesh unit.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.AlignedPartitionConnectivity

open TerminalEscapes

private theorem min_modEq (M x y base : ℤ) (hx : Int.ModEq M x base) (hy : Int.ModEq M y base) :
    Int.ModEq M (min x y) base := by
  rcases le_total x y with h | h
  · simpa only [min_eq_left h] using hx
  · simpa only [min_eq_right h] using hy

private theorem max_modEq (M x y base : ℤ) (hx : Int.ModEq M x base) (hy : Int.ModEq M y base) :
    Int.ModEq M (max x y) base := by
  rcases le_total x y with h | h
  · simpa only [max_eq_right h] using hy
  · simpa only [max_eq_left h] using hx

private theorem face_forward (A B : HalfOpenLatticeBox 3) (u v : Site 3) (axis : Fin 3)
    (hu : u ∈ A.finsetCells) (hv : v ∈ B.finsetCells) (hDisj : Disjoint A.finsetCells B.finsetCells)
    (hStep : v axis = u axis + 1) (hOther : ∀ j ≠ axis, u j = v j) :
    A.upper axis = B.lower axis := by
  have hu' := (A.mem_finsetCells_iff u).mp hu
  have hv' := (B.mem_finsetCells_iff v).mp hv
  have hA : A.upper axis = v axis := by
    have hAU := hu' axis
    by_contra hn
    have hVA : v ∈ A.finsetCells := by
      rw [HalfOpenLatticeBox.mem_finsetCells_iff]
      intro j
      by_cases hj : j = axis
      · subst j
        omega
      · rw [← hOther j hj]
        exact hu' j
    exact Finset.disjoint_left.mp hDisj hVA hv
  have hB : B.lower axis = v axis := by
    have hBL := hv' axis
    by_contra hn
    have hUB : u ∈ B.finsetCells := by
      rw [HalfOpenLatticeBox.mem_finsetCells_iff]
      intro j
      by_cases hj : j = axis
      · subst j
        omega
      · rw [hOther j hj]
        exact hv' j
    exact Finset.disjoint_left.mp hDisj hu hUB
  exact hA.trans hB.symm

theorem fat_face_of_unit_step (a : ℕ) (A B : HalfOpenLatticeBox 3) (base : Site 3)
    (hPhaseA : ∀ j, Int.ModEq (a : ℤ) (A.lower j) (base j) ∧ Int.ModEq (a : ℤ) (A.upper j) (base j))
    (hPhaseB : ∀ j, Int.ModEq (a : ℤ) (B.lower j) (base j) ∧ Int.ModEq (a : ℤ) (B.upper j) (base j))
    (hDisj : Disjoint A.finsetCells B.finsetCells) (u v : Site 3)
    (hu : u ∈ A.finsetCells) (hv : v ∈ B.finsetCells) (hStep : LatticeUnitAdjacent u v) :
    FatRectangularFaceAdjacent a A B := by
  obtain ⟨axis, hs, he⟩ := hStep
  have hu' := (A.mem_finsetCells_iff u).mp hu
  have hv' := (B.mem_finsetCells_iff v).mp hv
  refine ⟨axis, ?_, ?_⟩
  · rcases hs with hs | hs
    · exact Or.inl (face_forward A B u v axis hu hv hDisj hs he)
    · exact Or.inr (face_forward B A v u axis hv hu hDisj.symm hs (fun j hj => (he j hj).symm))
  · intro j hj
    have huj := hu' j
    have hvj := hv' j
    rw [← he j hj] at hvj
    have hPos : 0 < min (A.upper j) (B.upper j) - max (A.lower j) (B.lower j) := by
      have hl := max_le huj.1 hvj.1
      have hh := lt_min huj.2 hvj.2
      omega
    have hLo := max_modEq (a : ℤ) _ _ _ (hPhaseA j).1 (hPhaseB j).1
    have hHi := min_modEq (a : ℤ) _ _ _ (hPhaseA j).2 (hPhaseB j).2
    exact Int.le_of_dvd hPos (Int.modEq_iff_dvd.mp (hLo.trans hHi.symm))

/-- A literal site path in a disjoint aligned box union induces a genuine
fat-face path between its endpoint owners. No global endpoint subdivision
and no assumed cell-graph connectivity are needed. -/
theorem box_path_of_site_path {ι : Type} [Fintype ι] (a : ℕ)
    (box : ι → HalfOpenLatticeBox 3) (base : Site 3)
    (hPhase : ∀ i j, Int.ModEq (a : ℤ) ((box i).lower j) (base j) ∧
      Int.ModEq (a : ℤ) ((box i).upper j) (base j))
    (hDisj : Pairwise fun i j => Disjoint (box i).finsetCells (box j).finsetCells)
    {i j : ι} {u v : Site 3} (hu : u ∈ (box i).finsetCells) (hv : v ∈ (box j).finsetCells)
    (hPath : Relation.ReflTransGen
      (RegionUnitAdjacent (Finset.univ.biUnion (fun i => (box i).finsetCells))) u v) :
    Relation.ReflTransGen (fun i j => FatRectangularFaceAdjacent a (box i) (box j)) i j := by
  classical
  have hLift : ∀ {v}, Relation.ReflTransGen
      (RegionUnitAdjacent (Finset.univ.biUnion (fun i => (box i).finsetCells))) u v →
      ∀ {j}, v ∈ (box j).finsetCells →
      Relation.ReflTransGen (fun i j => FatRectangularFaceAdjacent a (box i) (box j)) i j := by
    intro v hp
    induction hp with
    | refl =>
      intro j hv
      by_cases hij : i = j
      · subst j
        exact .refl
      · exact (Finset.disjoint_left.mp (hDisj hij) hu hv).elim
    | @tail x v _ hXV ih =>
      intro j hv
      obtain ⟨k, _, hx⟩ := Finset.mem_biUnion.mp hXV.1
      by_cases hkj : k = j
      · exact ih (hkj ▸ hx)
      · exact (ih hx).tail (fat_face_of_unit_step a (box k) (box j) base (hPhase k) (hPhase j)
          (hDisj hkj) x v hx hv hXV.2.2)
  exact hLift hPath hv

/-- The converse bridge uses actual neighbors on the fat common faces,
then actual integer-box paths inside the participating cells. -/
theorem site_path_of_box_path {ι : Type} [Fintype ι] (a : ℕ) (ha : 0 < a)
    (box : ι → HalfOpenLatticeBox 3) (hPos : ∀ i j, (box i).lower j < (box i).upper j)
    {i j : ι} {u v : Site 3} (hu : u ∈ (box i).finsetCells) (hv : v ∈ (box j).finsetCells)
    (hPath : Relation.ReflTransGen (fun i j => FatRectangularFaceAdjacent a (box i) (box j)) i j) :
    Relation.ReflTransGen (RegionUnitAdjacent (Finset.univ.biUnion (fun i => (box i).finsetCells))) u v := by
  have hp := facePath_of_fatBoxPath box (Int.natCast_pos.mpr ha) hPos hPath
    (((box i).mem_finsetCells_iff _).mp hu) (((box j).mem_finsetCells_iff _).mp hv)
  have hMem (z : Site 3) (hz : z ∈ ⋃ i, (box i).cells) :
      z ∈ Finset.univ.biUnion (fun i => (box i).finsetCells) := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ((box i).mem_finsetCells_iff _).mpr hi⟩
  apply Relation.ReflTransGen.mono ?_ hp
  intro x z h
  obtain ⟨axis, hs, he⟩ := h.2.2
  exact ⟨hMem x h.1, hMem z h.2.1, axis, hs.imp Eq.symm Eq.symm, he⟩

end ContinuousRectangleTilings.AlignedPartitionConnectivity
