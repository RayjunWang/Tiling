import Theorems.RectangleTilingsPrivateWrapperSlices

/-! Connected literal wrapper slices outside the common joining band. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours

def activeNative {κ : Type} [Fintype κ] (start : κ → ℤ) (height : κ → ℕ) (z : ℤ) : Finset κ := by
  classical
  exact Finset.univ.filter (fun i => start i ≤ z ∧ z < start i + (height i : ℤ))

def activeColumn {κ : Type} [Fintype κ] (start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (z : ℤ) : Finset κ :=
  activeNative (columnStart start level) (columnHeight start height level length) z

def inactiveColumn {κ : Type} [Fintype κ] (start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (z : ℤ) : Finset κ := by
  classical
  exact activeColumn start height level length z \ activeNative start height z

theorem arena_slice_active_inactive {κ : Type} [Fintype κ]
    (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s z : ℤ)
    (hOrdered : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0)
    (hz : z < level ∨ level + (length : ℤ) ≤ z) :
    {p | liftSite z p ∈ arena a T q y start height level length left right s} =
      {p | ∃ i ∈ activeNative start height z, p ∈ cells a (T i) (q i) (y i)} ∪
        {p | ∃ i ∈ inactiveColumn start height level length z, p ∈ (square a (q i)).cells} := by
  classical
  rw [arena_slice_outside_common a T q y start height level length left right s z hOrdered hX hz]
  ext p
  constructor
  · rintro (⟨i, hl, hu, hp⟩ | ⟨i, hl, hu, hp⟩)
    · exact Or.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, hu⟩, hp⟩
    · by_cases hi : i ∈ activeNative start height z
      · exact Or.inl ⟨i, hi, piece_subset_cells a (T i) (q i) (y i) 2 (target_mem a (T i) (q i) (y i) hp)⟩
      · exact Or.inr ⟨i, Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, hu⟩, hi⟩, ((square a (q i)).mem_finsetCells_iff _).mp hp⟩
  · rintro (⟨i, hi, hp⟩ | ⟨i, hi, hp⟩)
    · have hn := (Finset.mem_filter.mp hi).2
      exact Or.inl ⟨i, hn.1, hn.2, hp⟩
    · have hn := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
      exact Or.inr ⟨i, hn.1, hn.2, ((square a (q i)).mem_finsetCells_iff _).mpr hp⟩

/-- A genuine exterior path theorem for the literal constructed wrapper.
Normal lengths need no bound: only simultaneously active source rooms
must be separated, and physical three-dimensional separation proves the
needed transverse separation on each actual slice. -/
theorem exterior_slice_connected_outside_common {κ : Type} [Fintype κ]
    (a : ℕ) (ha : 0 < a) (B : HalfOpenLatticeBox 2)
    (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2) (y start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s z D R : ℤ)
    (hD : 0 ≤ D) (hR : 0 ≤ R)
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
    (hz : z < level ∨ level + (length : ℤ) ≤ z) :
    RegionPathConnected LatticeUnitAdjacent
      (B.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right s}) := by
  classical
  have hOrd (i : κ) (j : Fin 2) : (T i).lower j ≤ (T i).upper j := (hT i j).2.1
  rw [arena_slice_active_inactive a T q y start height level length left right s z hOrd hSourceX hz]
  apply separated_escapes_and_columns_exterior_connected
    (activeNative start height z) (inactiveColumn start height level length z)
    a ha B T q y D R (fun i => square a (q i)) hD hR
    (fun i _ => hT i) (fun i _ => hFat i) (fun i _ => hQInside i)
    (fun i _ => hyInside i) (fun i _ => hQ i) (fun i _ => hy i) (fun i _ => hRoom i)
  · intro i hi k hk hik
    have hzi := (Finset.mem_filter.mp hi).2
    have hzk := (Finset.mem_filter.mp hk).2
    simpa only [HalfOpenLatticeBox.SeparatedBy, add_assoc] using
      tailPrismBox_projected_separation (T i) (T k) (start i) (start k) (height i) (height k)
      (2 * (D + R) + 1) z (by omega) hzi hzk (hPhysical hik)
  · intro i _ j
    exact hQInside i j
  · intro i _ j
    have hp := Int.natCast_pos.mpr ha
    change q i j < q i j + (a : ℤ)
    omega
  · intro i _ k _ hik
    exact hColumns hik
  · intro k hk i hi j
    have hki : i ≠ k := by
      intro he
      subst k
      exact (Finset.mem_sdiff.mp hk).2 hi
    obtain ⟨axis, hs⟩ := hForeign i k hki j
    exact ⟨axis, hs.symm⟩

end ContinuousRectangleTilings.PrivateWrapper
