import Theorems.RectangleTilingsPrivateWrapperBackbone
import Theorems.RectangleTilingsPrivateWrapperSliceExterior

/-! Three-dimensional exterior paths around the actual collective wrapper. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem normal_line_path {U : Set (Site 3)} (p : Site 2) (s t : ℤ)
    (hSafe : ∀ z, min s t ≤ z → z ≤ max s t → liftSite z p ∈ U) :
    RegionPath LatticeUnitAdjacent U (liftSite s p) (liftSite t p) := by
  let C := lineBox (liftSite s p) (liftSite t p)
  have hSub : C.cells ⊆ U := by
    intro u hu
    have hn := hu 0
    change min s t ≤ u 0 ∧ u 0 < max s t + 1 at hn
    have he : u = liftSite (u 0) p := by
      funext j
      refine Fin.cases rfl (fun k => ?_) j
      have hk := hu k.succ
      change min (p k) (p k) ≤ u k.succ ∧ u k.succ < max (p k) (p k) + 1 at hk
      rw [min_self, max_self] at hk
      change u k.succ = p k
      omega
    rw [he]
    exact hSafe (u 0) hn.1 (by omega)
  have hp := C.unit_connected
    ((C.mem_finsetCells_iff _).mp (line_source_mem (liftSite s p) (liftSite t p)))
    ((C.mem_finsetCells_iff _).mp (line_target_mem (liftSite s p) (liftSite t p)))
  exact Relation.ReflTransGen.mono (fun _ _ h => ⟨hSub h.1, hSub h.2.1, h.2.2⟩) hp

namespace PrivateWrapper

/-- A free site in the central slice stays free on descent to the first
slice below it. The physical native rooms have a literal one-unit gap
before the joining band; columns only shrink outside that band. -/
theorem middle_descent_free {κ : Type} [Fintype κ]
    (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s : ℤ)
    (hOrdered : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hSourceX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0)
    (hGap : ∀ i, start i + (height i : ℤ) + 1 ≤ level ∨ level + (length : ℤ) ≤ start i)
    (p : Site 2) (z : ℤ) (hz : level ≤ z ∧ z < level + (length : ℤ))
    (hp : liftSite z p ∉ arena a T q y start height level length left right s) :
    ∀ t, level - 1 ≤ t → t < level + (length : ℤ) →
      liftSite t p ∉ arena a T q y start height level length left right s := by
  classical
  intro t hLow hHigh ht
  apply hp
  rw [arena_eq a T q y start height level length left right s hOrdered hSourceX] at ht ⊢
  rcases Finset.mem_union.mp ht with hCore | hLocal
  · apply Finset.mem_union_left
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hCore
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
    cases i with
    | inl i =>
      have hb := (tailPrismBox_slice _ _ _ _ _).mp hi
      have hC := column_contains_common start height level length i
      exact (tailPrismBox_slice _ _ _ _ _).mpr ⟨hC.1.trans hz.1, hz.2.trans_le hC.2, hb.2.2⟩
    | inr i =>
      cases i with
      | inl i =>
        have hb := (tailPrismBox_slice level length (PrivateColumnComb.stem a (q i) s) t p).mp hi
        exact (tailPrismBox_slice _ _ _ _ _).mpr ⟨hz.1, hz.2, hb.2.2⟩
      | inr i =>
        have hb := (tailPrismBox_slice level length (PrivateColumnComb.spine a left right s) t p).mp hi
        exact (tailPrismBox_slice _ _ _ _ _).mpr ⟨hz.1, hz.2, hb.2.2⟩
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hLocal
    have hb := (localArena_slice a T q y start height i t p).mp hi
    rcases hGap i with h | h <;> omega

/-- Slice paths outside the joining band, literal descent through that
band, and an actual unused normal line together give full exterior
connectivity. The descent and backbone hypotheses have concrete checked
constructors in this module chain. -/
theorem exterior_connected_of_slice_paths {κ : Type} [Fintype κ]
    (a : ℕ) (B : HalfOpenLatticeBox 2) (ambientStart : ℤ) (ambientHeight : ℕ)
    (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2) (y start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s : ℤ)
    (hOrdered : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hSourceX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0)
    (hGap : ∀ i, start i + (height i : ℤ) + 1 ≤ level ∨ level + (length : ℤ) ≤ start i)
    (hBand : ambientStart ≤ level - 1 ∧ level + (length : ℤ) ≤ ambientStart + ambientHeight)
    (hSlices : ∀ z, z < level ∨ level + (length : ℤ) ≤ z →
      RegionPathConnected LatticeUnitAdjacent
        (B.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right s}))
    (backbone : Site 2) (hBackbone : backbone ∈ B.cells)
    (hUnused : ∀ z, liftSite z backbone ∉ arena a T q y start height level length left right s) :
    RegionPathConnected LatticeUnitAdjacent
      ((tailPrismBox ambientStart ambientHeight B).cells \
        (arena a T q y start height level length left right s : Set (Site 3))) := by
  let U := (tailPrismBox ambientStart ambientHeight B).cells \
    (arena a T q y start height level length left right s : Set (Site 3))
  have hInside (z : ℤ) (hz : ambientStart ≤ z ∧ z < ambientStart + ambientHeight)
      (p : Site 2) (hp : p ∈ B.cells) : liftSite z p ∈ (tailPrismBox ambientStart ambientHeight B).cells := by
    intro j
    refine Fin.cases hz (fun k => hp k) j
  have liftPath (z : ℤ) (hz : ambientStart ≤ z ∧ z < ambientStart + ambientHeight)
      {p r : Site 2} (hp : p ∈ B.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right s})
      (hr : r ∈ B.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right s})
      (h : RegionPath LatticeUnitAdjacent
        (B.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right s}) p r) :
      RegionPath LatticeUnitAdjacent U (liftSite z p) (liftSite z r) := by
    apply Relation.ReflTransGen.lift (liftSite z) ?_ h
    intro u v huv
    exact ⟨⟨hInside z hz u huv.1.1, huv.1.2⟩,
      ⟨hInside z hz v huv.2.1.1, huv.2.1.2⟩, liftSite_adjacent z huv.2.2⟩
  have backbonePath (z : ℤ) (hz : ambientStart ≤ z ∧ z < ambientStart + ambientHeight) :
      RegionPath LatticeUnitAdjacent U (liftSite z backbone) (liftSite ambientStart backbone) := by
    apply normal_line_path
    intro t ht ht'
    exact ⟨hInside t (by constructor <;> omega) backbone hBackbone, hUnused t⟩
  have reach (z : ℤ) (hz : ambientStart ≤ z ∧ z < ambientStart + ambientHeight)
      (p : Site 2) (hp : p ∈ B.cells) (hFree : liftSite z p ∉ arena a T q y start height level length left right s) :
      RegionPath LatticeUnitAdjacent U (liftSite z p) (liftSite ambientStart backbone) := by
    by_cases hOutside : z < level ∨ level + (length : ℤ) ≤ z
    · exact (liftPath z hz ⟨hp, hFree⟩ ⟨hBackbone, hUnused z⟩
        (hSlices z hOutside ⟨hp, hFree⟩ ⟨hBackbone, hUnused z⟩)).trans (backbonePath z hz)
    · have hZ : level ≤ z ∧ z < level + (length : ℤ) := by omega
      have hExit : ambientStart ≤ level - 1 ∧ level - 1 < ambientStart + ambientHeight := by omega
      have hClear := middle_descent_free a T q y start height level length left right s hOrdered hSourceX hGap p z hZ hFree
      have hDescent : RegionPath LatticeUnitAdjacent U (liftSite z p) (liftSite (level - 1) p) := by
        apply normal_line_path
        intro t ht ht'
        refine ⟨hInside t (by constructor <;> omega) p hp, hClear t (by omega) (by omega)⟩
      have hExitFree := hClear (level - 1) le_rfl (by omega)
      exact hDescent.trans ((liftPath (level - 1) hExit ⟨hp, hExitFree⟩ ⟨hBackbone, hUnused _⟩
        (hSlices (level - 1) (Or.inl (by omega)) ⟨hp, hExitFree⟩ ⟨hBackbone, hUnused _⟩)).trans
          (backbonePath (level - 1) hExit))
  have toBackbone (u : Site 3) (hu : u ∈ U) :
      RegionPath LatticeUnitAdjacent U u (liftSite ambientStart backbone) := by
    have he : u = liftSite (u 0) (fun j => u j.succ) := by
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    have hz : ambientStart ≤ u 0 ∧ u 0 < ambientStart + ambientHeight := hu.1 0
    have hp : (fun j => u j.succ) ∈ B.cells := fun j => hu.1 j.succ
    rw [he]
    exact reach (u 0) hz (fun j => u j.succ) hp (by simpa only [← he] using hu.2)
  intro u v hu hv
  exact (toBackbone u hu).trans (Relation.ReflTransGen.symmetric
    (fun _ _ ⟨hx, hy, j, hs, he⟩ => ⟨hy, hx, j, hs.symm, fun k hk => (he k hk).symm⟩) (toBackbone v hv))

/-- Full exterior connectivity of the actual wrapper, with slice paths
and the unused normal backbone both constructed from literal numerical
geometry. The normal lengths of native rooms remain unrestricted. -/
theorem exterior_connected {κ : Type} [Fintype κ]
    (a N bound : ℕ) (ha : 0 < a) (B : HalfOpenLatticeBox 2)
    (ambientStart : ℤ) (ambientHeight : ℕ) (T : κ → HalfOpenLatticeBox 2)
    (q : κ → Site 2) (y start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s D R : ℤ)
    (hD : 0 ≤ D) (hR : 0 ≤ R) (hN : Fintype.card κ ≤ N) (haBound : a ≤ bound)
    (hHull : ∀ i, (hull a (T i) (q i) (y i)).upper 1 -
      (hull a (T i) (q i) (y i)).lower 1 ≤ (bound : ℤ))
    (hLookup : ∀ j, 2 * reach (N + 1) 1 bound 1 0 + 1 ≤ B.upper j - B.lower j)
    (hT : ∀ i, (T i).IsNestedIn B)
    (hFat : ∀ i j, (a : ℤ) ≤ (T i).upper j - (T i).lower j)
    (hSourceX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0)
    (hQInside : ∀ i j, B.lower j < q i j ∧ q i j + (a : ℤ) < B.upper j)
    (hyInside : ∀ i, B.lower 1 ≤ y i ∧ y i + (a : ℤ) ≤ B.upper 1)
    (hQ : ∀ i j, |q i j - (T i).lower j| ≤ D)
    (hy : ∀ i, |y i - (T i).lower 1| ≤ R)
    (hRoom : ∀ i j, (T i).upper j - (T i).lower j + 2 * (D + R) < B.upper j - B.lower j)
    (hPhysical : Pairwise fun i k =>
      (tailPrismBox (start i) (height i) (T i)).SeparatedBy
        (tailPrismBox (start k) (height k) (T k)) (2 * (D + R) + 1))
    (hColumns : Pairwise fun i k => (square a (q i)).SeparatedBy (square a (q k)) 1)
    (hForeign : ∀ i k, i ≠ k → ∀ j : Fin 3,
      (piece a (T i) (q i) (y i) j).SeparatedBy (square a (q k)) 1)
    (hGap : ∀ i, start i + (height i : ℤ) + 1 ≤ level ∨ level + (length : ℤ) ≤ start i)
    (hBand : ambientStart ≤ level - 1 ∧ level + (length : ℤ) ≤ ambientStart + ambientHeight) :
    RegionPathConnected LatticeUnitAdjacent
      ((tailPrismBox ambientStart ambientHeight B).cells \
        (arena a T q y start height level length left right s : Set (Site 3))) := by
  have hOrd (i : κ) (j : Fin 2) := (hT i j).2.1
  obtain ⟨backbone, hBackbone, hUnused⟩ := exists_normal_backbone a N bound B T q y start height
    level length left right s hN haBound hHull hOrd hSourceX hLookup
  exact exterior_connected_of_slice_paths a B ambientStart ambientHeight T q y start height level length left right s
    hOrd hSourceX hGap hBand
    (fun z hz => exterior_slice_connected_outside_common a ha B T q y start height level length left right s z D R
      hD hR hT hFat hSourceX hQInside hyInside hQ hy hRoom hPhysical hColumns hForeign hz)
    backbone hBackbone hUnused

end PrivateWrapper
end ContinuousRectangleTilings
