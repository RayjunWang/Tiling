import Theorems.RectangleTilingsCapPrismGrid
import Theorems.RectangleTilingsPrivateColumnPlacement
import Theorems.RectangleTilingsSparsePaletteSeparation

/-! Choose one private receiver footprint on each literal cap prism face. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

/-- Each receiving room uses a private transverse window cut out of
its cap cell. Only a short coordinate of any foreign rod is excluded.
The earliest fixed cap thickness is absent from the search bound. -/
theorem exists_privateCapReceiverFootprints {ι κ : Type} (I : Finset ι) (C : ι → HalfOpenLatticeBox 2)
    (J : Finset κ) (O : κ → HalfOpenLatticeBox 2) (M a width margin : ℕ) (hM : 0 < M) (ha : 0 < a)
    (hSmall : ∀ q ∈ J, ∃ j, (O q).upper j - (O q).lower j ≤ (width : ℤ))
    (hRoom : ∀ p ∈ I, ∀ j,
      2 * (PrivateColumnPlacement.lookupWidth 1 J.card M width a margin : ℤ) + (a : ℤ) + 2 * (margin : ℤ)
        ≤ (C p).upper j - (C p).lower j)
    (hPair : (I : Set ι).PairwiseDisjoint fun p => (C p).finsetCells) (phase : ι → Site 2) :
    ∃ anchor : ι → Site 2,
      let E : ι → HalfOpenLatticeBox 2 := fun p => SparseDetours.square a (anchor p)
      (∀ p ∈ I, ∀ j, (C p).lower j + (margin : ℤ) ≤ (E p).lower j ∧
        (E p).upper j + (margin : ℤ) ≤ (C p).upper j ∧ (E p).lower j ≡ phase p j [ZMOD (M : ℤ)]) ∧
      (∀ p ∈ I, ∀ q ∈ J, (E p).SeparatedBy (O q) (margin : ℤ)) ∧
      ((I : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) ((2 * margin : ℕ) : ℤ)) := by
  classical
  let F (j : Fin 2) := J.filter fun q => (O q).upper j - (O q).lower j ≤ (width : ℤ)
  have hA : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
  have hLocal (p : ↥I) : ∃ pos : Site 2,
      let E := SparseDetours.square a pos
      (∀ j, (C p).lower j + (margin : ℤ) ≤ E.lower j ∧
        E.upper j + (margin : ℤ) ≤ (C p).upper j ∧ E.lower j ≡ phase p j [ZMOD (M : ℤ)]) ∧
      ∀ q ∈ J, E.SeparatedBy (O q) (margin : ℤ) := by
    have hr (j : Fin 2) := hRoom p p.property j
    obtain ⟨center, hcenter, _⟩ := PrivateColumnPlacement.exists_private_columns ({()} : Finset Unit)
      F O 1 J.card M width a margin margin hM (by simp) (fun j => Finset.card_filter_le _ _)
      (fun j q hq => (Finset.mem_filter.mp hq).2) (C p) (fun _ => (C p).lower) (fun _ => phase p)
      (fun _ _ j => by
        change (C p).lower j ≤ (C p).lower j ∧ (C p).lower j + (a : ℤ) ≤ (C p).upper j
        exact ⟨le_rfl, by have h := hr j; omega⟩) hr
    have h := hcenter () (by simp)
    refine ⟨center (), ?_, ?_⟩
    · intro j
      simpa only [SparseDetours.square] using ⟨(h j).1, (h j).2.1, (h j).2.2.2.1⟩
    · intro q hq
      obtain ⟨j, hj⟩ := hSmall q hq
      have hc := (h j).2.2.2.2 q (Finset.mem_filter.mpr ⟨hq, hj⟩)
      exact ⟨j, hc⟩
  choose pos hPos hAvoid using hLocal
  let anchor (p : ι) : Site 2 := if hp : p ∈ I then pos ⟨p, hp⟩ else 0
  have hRead (p : ι) (hp : p ∈ I) : anchor p = pos ⟨p, hp⟩ := dif_pos hp
  have hShape (p : ι) (hp : p ∈ I) (j : Fin 2) :=
    show (C p).lower j + (margin : ℤ) ≤ (SparseDetours.square a (anchor p)).lower j ∧
      (SparseDetours.square a (anchor p)).upper j + (margin : ℤ) ≤ (C p).upper j ∧
      (SparseDetours.square a (anchor p)).lower j ≡ phase p j [ZMOD (M : ℤ)] by
    rw [hRead p hp]
    exact hPos ⟨p, hp⟩ j
  refine ⟨anchor, hShape, ?_, ?_⟩
  · intro p hp q hq
    change (SparseDetours.square a (anchor p)).SeparatedBy (O q) (margin : ℤ)
    rw [hRead p hp]
    exact hAvoid ⟨p, hp⟩ q hq
  · intro p hp q hq he
    have hPositive (v : ι) (hv : v ∈ I) (j : Fin 2) : (C v).lower j < (C v).upper j := by
      have h := hRoom v hv j
      omega
    have hSet : Disjoint (C p).cells (C q).cells := by
      apply Set.disjoint_left.mpr
      intro u hu hv
      exact Finset.disjoint_left.mp (hPair hp hq he)
        (((C p).mem_finsetCells_iff u).mpr hu) (((C q).mem_finsetCells_iff u).mpr hv)
    obtain ⟨j, hd⟩ := HalfOpenLatticeBox.separatedBy_zero_of_disjoint (hPositive p hp) (hPositive q hq) hSet
    refine ⟨j, ?_⟩
    have hP := hShape p hp j
    have hQ := hShape q hq j
    push_cast
    rcases hd with h | h
    · left
      omega
    · right
      omega

end ContinuousRectangleTilings

