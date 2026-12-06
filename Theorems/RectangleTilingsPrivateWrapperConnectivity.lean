import Theorems.RectangleTilingsPrivateWrapper

/-! Actual connectivity of the collective wrapper, before any charge routing. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes TerminalEscapePartition SparseDetours AlignedPartitionConnectivity

theorem core_unit_connected {κ : Type} [Fintype κ] (a : ℕ) (ha : 0 < a)
    (q : κ → Site 2) (start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s : ℤ)
    (hH : a ≤ length) (hWidth : (a : ℤ) ≤ right - left)
    (hSpan : ∀ i, left ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ right)
    (hY : ∀ i, q i 1 + (a : ℤ) + a ≤ s ∨ s + (a : ℤ) + a ≤ q i 1)
    (u v : Site 3) (hu : u ∈ coreArena a q start height level length left right s)
    (hv : v ∈ coreArena a q start height level length left right s) :
    Relation.ReflTransGen (RegionUnitAdjacent (coreArena a q start height level length left right s)) u v := by
  have hY' (i : κ) : q i 1 + (a : ℤ) ≤ s ∨ s + (a : ℤ) ≤ q i 1 := by rcases hY i with h | h; exact Or.inl (by omega); exact Or.inr (by omega)
  have hFat := PrivateColumnComb.cells_fat a q (columnStart start level) (columnHeight start height level length)
    level length left right s hH (column_contains_common start height level length) hWidth hY
  have hRoot := PrivateColumnComb.connected a q (columnStart start level) (columnHeight start height level length)
    level length left right s hH (column_contains_common start height level length) hSpan hY'
  obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hv
  have hPath : Relation.ReflTransGen (fun i j => FatRectangularFaceAdjacent a
      (coreCell a q start height level length left right s i) (coreCell a q start height level length left right s j)) i j :=
    (Relation.ReflTransGen.symmetric (fun _ _ h => fatRectangularFaceAdjacent_symm _ h) (hRoot i)).trans (hRoot j)
  exact site_path_of_box_path a ha (coreCell a q start height level length left right s)
    (fun i j => by
      have hf : (a : ℤ) ≤ (coreCell a q start height level length left right s i).upper j -
          (coreCell a q start height level length left right s i).lower j := hFat i j
      have ha' := Int.natCast_pos.mpr ha
      omega) hui hvj hPath

theorem core_nonempty {κ : Type} [Fintype κ] (a : ℕ) (ha : 0 < a)
    (q : κ → Site 2) (start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s : ℤ)
    (hH : a ≤ length) (hWidth : (a : ℤ) ≤ right - left) :
    (coreArena a q start height level length left right s).Nonempty := by
  let C := tailPrismBox level length (PrivateColumnComb.spine a left right s)
  have hMem : C.lower ∈ C.finsetCells := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · change level ≤ level ∧ level < level + (length : ℤ)
      have ha' := Int.natCast_pos.mpr ha
      have hH' := Int.ofNat_le.mpr hH
      constructor <;> omega
    · fin_cases j
      · change left ≤ left ∧ left < right
        have ha' := Int.natCast_pos.mpr ha
        constructor <;> omega
      · change s ≤ s ∧ s < s + (a : ℤ)
        have ha' := Int.natCast_pos.mpr ha
        constructor <;> omega
  exact ⟨C.lower, Finset.mem_biUnion.mpr ⟨.inr (.inr ()), Finset.mem_univ _, hMem⟩⟩

theorem native_q_joint {κ : Type} [Fintype κ] (a : ℕ) (ha : 0 < a)
    (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2) (y start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s : ℤ) (hHeight : ∀ i, a ≤ height i) (i : κ) :
    liftSite (start i) (q i) ∈ localArena a T q y start height i ∧
      liftSite (start i) (q i) ∈ coreArena a q start height level length left right s := by
  have ha' := Int.natCast_pos.mpr ha
  have hQ : q i ∈ (square a (q i)).finsetCells := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    change q i j ≤ q i j ∧ q i j < q i j + (a : ℤ)
    constructor <;> omega
  have hNormal : start i < start i + (height i : ℤ) := by have hh := Int.ofNat_le.mpr (hHeight i); omega
  have hQ3 : liftSite (start i) (q i) ∈ (tailPrismBox (start i) (height i) (square a (q i))).finsetCells := by
    rw [← tailPrismCells_box]
    apply (mem_tailPrismCells _ _ _ _).mpr
    exact ⟨by simp [liftSite], by simpa [liftSite] using hNormal, by simpa [liftSite] using hQ⟩
  constructor
  · apply (mem_tailPrismCells _ _ _ _).mpr
    refine ⟨by simp [liftSite], by simpa [liftSite] using hNormal, ?_⟩
    simpa only [liftSite, Fin.cons_succ] using piece_subset_cells a (T i) (q i) (y i) 2 (target_mem a (T i) (q i) (y i) hQ)
  · exact Finset.mem_biUnion.mpr ⟨.inl i, Finset.mem_univ _, native_q_subset_column a q start height level length left right s i hQ3⟩

/-- The entire actually assembled wrapper is connected by literal unit
steps. Each local terminal joins its long private column at its original
Q cell, and the common comb connects all those columns. -/
theorem unit_connected {κ : Type} [Fintype κ] (a : ℕ) (ha : 0 < a)
    (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2) (y start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s : ℤ)
    (hFat : ∀ i j, (a : ℤ) ≤ (T i).upper j - (T i).lower j) (hHeight : ∀ i, a ≤ height i)
    (hSourceX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0)
    (hH : a ≤ length) (hWidth : (a : ℤ) ≤ right - left)
    (hSpan : ∀ i, left ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ right)
    (hY : ∀ i, q i 1 + (a : ℤ) + a ≤ s ∨ s + (a : ℤ) + a ≤ q i 1)
    (u v : Site 3) (hu : u ∈ arena a T q y start height level length left right s)
    (hv : v ∈ arena a T q y start height level length left right s) :
    Relation.ReflTransGen (RegionUnitAdjacent (arena a T q y start height level length left right s)) u v := by
  have hOrd (i : κ) (j : Fin 2) : (T i).lower j ≤ (T i).upper j := by have hh := hFat i j; omega
  obtain ⟨root, hRoot⟩ := core_nonempty a ha q start height level length left right s hH hWidth
  have liftCore {p r : Site 3} (h : Relation.ReflTransGen
      (RegionUnitAdjacent (coreArena a q start height level length left right s)) p r) :
      Relation.ReflTransGen (RegionUnitAdjacent (arena a T q y start height level length left right s)) p r :=
    Relation.ReflTransGen.mono (fun _ _ h =>
      ⟨core_subset_arena a T q y start height level length left right s h.1,
       core_subset_arena a T q y start height level length left right s h.2.1, h.2.2⟩) h
  have hToRoot (p : Site 3) (hp : p ∈ arena a T q y start height level length left right s) :
      Relation.ReflTransGen (RegionUnitAdjacent (arena a T q y start height level length left right s)) p root := by
    rw [arena_eq a T q y start height level length left right s hOrd hSourceX] at hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact liftCore (core_unit_connected a ha q start height level length left right s hH hWidth hSpan hY p root hp hRoot)
    · obtain ⟨i, _, hp⟩ := Finset.mem_biUnion.mp hp
      have hJoint := native_q_joint a ha T q y start height level length left right s hHeight i
      have hLocal := prism_unit_connected (start i) (height i) (ha.trans_le (hHeight i)) (cells a (T i) (q i) (y i))
        (fun p hp r hr => TerminalEscapes.unit_connected a ha (T i) (q i) (y i) (hFat i 0) p r hp hr) p _ hp hJoint.1
      have hLiftLocal : Relation.ReflTransGen (RegionUnitAdjacent (arena a T q y start height level length left right s))
          p (liftSite (start i) (q i)) :=
        Relation.ReflTransGen.mono (fun _ _ h =>
          ⟨local_subset_arena a T q y start height level length left right s hOrd hSourceX i h.1,
           local_subset_arena a T q y start height level length left right s hOrd hSourceX i h.2.1, h.2.2⟩) hLocal
      exact hLiftLocal.trans (liftCore (core_unit_connected a ha q start height level length left right s hH hWidth hSpan hY _ root hJoint.2 hRoot))
  exact (hToRoot u hu).trans (Relation.ReflTransGen.symmetric (RegionUnitAdjacent.symm _) (hToRoot v hv))

end ContinuousRectangleTilings.PrivateWrapper
