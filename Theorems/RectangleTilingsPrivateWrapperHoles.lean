import Theorems.RectangleTilingsPrivateWrapperPositive
import Theorems.RectangleTilingsFiniteChargeCatalogue

/-! Physical holes stay in their original whole terminal cells. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes TerminalEscapePartition SparseDetours

def sourceIndex {κ : Type} (a : ℕ) (ha : 0 < a) (T : κ → HalfOpenLatticeBox 2)
    (q : κ → Site 2) (y : κ → ℤ)
    (hFat : ∀ i j, (a : ℤ) ≤ (T i).upper j - (T i).lower j) (i : κ) : Index a T q y := by
  classical
  have hs : (.inl 0 : TerminalEscapePartition.Index) ∈ live a (T i) (q i) (y i) := by
    apply (mem_live _ _ _ _ _).mpr
    intro j
    rw [primitive_source]
    have hh := hFat i j
    have ha' := Int.natCast_pos.mpr ha
    omega
  exact .inl ⟨i, ⟨.inl 0, Finset.mem_erase.mpr ⟨by decide, hs⟩⟩⟩

theorem sourceIndex_injective {κ : Type} (a : ℕ) (ha : 0 < a) (T : κ → HalfOpenLatticeBox 2)
    (q : κ → Site 2) (y : κ → ℤ) (hFat : ∀ i j, (a : ℤ) ≤ (T i).upper j - (T i).lower j) :
    Function.Injective (sourceIndex a ha T q y hFat) := by
  intro i j h
  have he := Sum.inl.inj h
  exact congrArg Sigma.fst he

theorem sourceIndex_cell {κ : Type} (a : ℕ) (ha : 0 < a) (T : κ → HalfOpenLatticeBox 2)
    (q : κ → Site 2) (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s : ℤ)
    (hFat : ∀ i j, (a : ℤ) ≤ (T i).upper j - (T i).lower j) (i : κ) :
    cell a T q y start height level length left right s (sourceIndex a ha T q y hFat i) =
      tailPrismBox (start i) (height i) (T i) := by
  change tailPrismBox (start i) (height i) (primitive a (T i) (q i) (y i) (.inl 0)) = _
  rw [primitive_source]

def old {κ : Type} (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2) (y : κ → ℤ) :
    Index a T q y → Finset κ := by
  classical
  exact fun v => match v with
    | .inl p => if p.2.val = (.inl 0 : TerminalEscapePartition.Index) then {p.1} else ∅
    | .inr _ => ∅

theorem old_card {κ : Type} (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2) (y : κ → ℤ)
    (v : Index a T q y) : (old a T q y v).card ≤ 1 := by
  classical
  cases v with
  | inl p => by_cases h : p.2.val = (.inl 0 : TerminalEscapePartition.Index) <;> simp [old, h]
  | inr p => simp [old]

theorem old_cell {κ : Type} (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s : ℤ)
    (v : Index a T q y) (i : κ) (hi : i ∈ old a T q y v) :
    cell a T q y start height level length left right s v = tailPrismBox (start i) (height i) (T i) := by
  classical
  cases v with
  | inr v => simp [old] at hi
  | inl p =>
    by_cases he : p.2.val = (.inl 0 : TerminalEscapePartition.Index)
    · have hi' : i = p.1 := by simpa only [old, he, if_true, Finset.mem_singleton] using hi
      subst i
      change tailPrismBox (start p.1) (height p.1) (primitive a (T p.1) (q p.1) (y p.1) p.2.val) = _
      rw [he, primitive_source]
    · simp only [old, he, if_false, Finset.notMem_empty] at hi

theorem source_old {κ : Type} (a : ℕ) (ha : 0 < a) (T : κ → HalfOpenLatticeBox 2)
    (q : κ → Site 2) (y : κ → ℤ) (hFat : ∀ i j, (a : ℤ) ≤ (T i).upper j - (T i).lower j) (i : κ) :
    old a T q y (sourceIndex a ha T q y hFat i) = {i} := by
  classical
  simp [old, sourceIndex]

theorem biUnion_sdiff_owned {V : Type} [Fintype V] {d : ℕ}
    (C H : V → Finset (Site d)) (hDisj : Pairwise fun v w => Disjoint (C v) (C w))
    (hSub : ∀ v, H v ⊆ C v) :
    Finset.univ.biUnion (fun v => C v \ H v) = Finset.univ.biUnion C \ Finset.univ.biUnion H := by
  classical
  ext u
  constructor
  · intro hu
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨huC, huH⟩ := Finset.mem_sdiff.mp hv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, huC⟩, ?_⟩
    intro hh
    obtain ⟨w, _, hw⟩ := Finset.mem_biUnion.mp hh
    by_cases he : v = w
    · subst w
      exact huH hw
    · exact Finset.disjoint_left.mp (hDisj he) huC (hSub w hw)
  · intro hu
    obtain ⟨huC, huH⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp huC
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, Finset.mem_sdiff.mpr
      ⟨hv, fun hh => huH (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hh⟩)⟩⟩

theorem old_union {κ : Type} [Fintype κ] (a : ℕ) (ha : 0 < a) (T : κ → HalfOpenLatticeBox 2)
    (q : κ → Site 2) (y : κ → ℤ) (H : κ → HalfOpenLatticeBox 3)
    (hFat : ∀ i j, (a : ℤ) ≤ (T i).upper j - (T i).lower j) :
    Finset.univ.biUnion (fun v => (old a T q y v).biUnion (fun i => (H i).finsetCells)) =
      Finset.univ.biUnion (fun i => (H i).finsetCells) := by
  classical
  ext u
  constructor
  · intro h
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    refine Finset.mem_biUnion.mpr ⟨sourceIndex a ha T q y hFat i, Finset.mem_univ _, ?_⟩
    rw [source_old]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_singleton_self i, hi⟩

theorem old_nested {κ : Type} (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s : ℤ)
    (H : κ → HalfOpenLatticeBox 3)
    (hNest : ∀ i, (H i).IsNestedIn (tailPrismBox (start i) (height i) (T i))) :
    ∀ v i, i ∈ old a T q y v → (H i).IsNestedIn (cell a T q y start height level length left right s v) := by
  intro v i hi
  rw [old_cell a T q y start height level length left right s v i hi]
  exact hNest i

/-- Exact literal residual: the old physical holes are subtracted once
from the assembled wrapper, in their original source cells. -/
theorem residual_eq {κ : Type} [Fintype κ] (a : ℕ) (ha : 0 < a)
    (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2) (y start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s : ℤ) (H : κ → HalfOpenLatticeBox 3)
    (hFat : ∀ i j, (a : ℤ) ≤ (T i).upper j - (T i).lower j)
    (hNest : ∀ i, (H i).IsNestedIn (tailPrismBox (start i) (height i) (T i)))
    (hDisj : Pairwise fun v w => Disjoint (cell a T q y start height level length left right s v).finsetCells
      (cell a T q y start height level length left right s w).finsetCells) :
    Finset.univ.biUnion (fun v => (cell a T q y start height level length left right s v).finsetCells \
      (old a T q y v).biUnion (fun i => (H i).finsetCells)) =
        arena a T q y start height level length left right s \ Finset.univ.biUnion (fun i => (H i).finsetCells) := by
  classical
  have hSub (v : Index a T q y) : (old a T q y v).biUnion (fun i => (H i).finsetCells) ⊆
      (cell a T q y start height level length left right s v).finsetCells := by
    intro z hz
    obtain ⟨i, hi, hz⟩ := Finset.mem_biUnion.mp hz
    have hn := old_nested a T q y start height level length left right s H hNest v i hi
    rw [HalfOpenLatticeBox.mem_finsetCells_iff] at hz ⊢
    intro j
    exact ⟨(hn j).1.trans (hz j).1, (hz j).2.trans_le (hn j).2.2⟩
  rw [biUnion_sdiff_owned _ _ hDisj hSub, old_union a ha T q y H hFat]
  rfl

def puncturedBoxCatalogue (P : Finset (Box 3)) (M : ℕ) : Finset (RectangleChargeRing P) := by
  classical
  exact (boxChargeCatalogueThree P M).biUnion (fun b => (insert 0 (boxChargeCatalogueThree P M)).image (fun h => b - h))

theorem punctured_box_charge_mem {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ) (hMpos : 0 < M) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (B H : HalfOpenLatticeBox 3) (hSub : H.finsetCells ⊆ B.finsetCells) :
    finiteRegionCharge P (B.finsetCells \ H.finsetCells) ∈ puncturedBoxCatalogue P M := by
  classical
  rw [finiteRegionCharge_sdiff_of_subset P _ _ hSub]
  exact Finset.mem_biUnion.mpr ⟨finiteRegionCharge P B.finsetCells,
    hP.latticeBoxCharge_mem_catalogue_three M hMpos hM B,
    Finset.mem_image.mpr ⟨finiteRegionCharge P H.finsetCells,
      Finset.mem_insert_of_mem (hP.latticeBoxCharge_mem_catalogue_three M hMpos hM H), rfl⟩⟩

theorem box_charge_mem_punctured {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ) (hMpos : 0 < M) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) (B : HalfOpenLatticeBox 3) :
    finiteRegionCharge P B.finsetCells ∈ puncturedBoxCatalogue P M := by
  classical
  refine Finset.mem_biUnion.mpr ⟨finiteRegionCharge P B.finsetCells,
    hP.latticeBoxCharge_mem_catalogue_three M hMpos hM B, ?_⟩
  exact Finset.mem_image.mpr ⟨0, Finset.mem_insert_self _ _, sub_zero _⟩

theorem residual_cell_charge_mem {κ : Type} {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ) (hMpos : 0 < M) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2) (y start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s : ℤ) (H : κ → HalfOpenLatticeBox 3)
    (hNest : ∀ i, (H i).IsNestedIn (tailPrismBox (start i) (height i) (T i))) (v : Index a T q y) :
    finiteRegionCharge P ((cell a T q y start height level length left right s v).finsetCells \
      (old a T q y v).biUnion (fun i => (H i).finsetCells)) ∈ puncturedBoxCatalogue P M := by
  classical
  cases v with
  | inr v => simpa [old] using box_charge_mem_punctured hP M hMpos hM (cell a T q y start height level length left right s (.inr v))
  | inl p =>
    by_cases he : p.2.val = (.inl 0 : TerminalEscapePartition.Index)
    · have hCell := old_cell a T q y start height level length left right s (.inl p) p.1 (by simp [old, he])
      have hHole : (old a T q y (.inl p)).biUnion (fun i => (H i).finsetCells) = (H p.1).finsetCells := by simp [old, he]
      rw [hHole]
      apply punctured_box_charge_mem hP M hMpos hM _ (H p.1)
      rw [hCell]
      intro z hz
      rw [HalfOpenLatticeBox.mem_finsetCells_iff] at hz ⊢
      intro j
      exact ⟨(hNest p.1 j).1.trans (hz j).1, (hz j).2.trans_le (hNest p.1 j).2.2⟩
    · simpa [old, he] using box_charge_mem_punctured hP M hMpos hM (cell a T q y start height level length left right s (.inl p))

theorem single_hole_charge_mem {ι : Type} {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ) (hMpos : 0 < M) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (B : HalfOpenLatticeBox 3) (S : Finset ι) (H : ι → HalfOpenLatticeBox 3)
    (hCount : S.card ≤ 1) (hSub : ∀ i ∈ S, (H i).finsetCells ⊆ B.finsetCells) :
    finiteRegionCharge P (B.finsetCells \ S.biUnion (fun i => (H i).finsetCells)) ∈ puncturedBoxCatalogue P M := by
  classical
  by_cases he : S = ∅
  · simpa [he] using box_charge_mem_punctured hP M hMpos hM B
  · have hPos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
    have hiS : i ∈ S := by rw [hi]; exact Finset.mem_singleton_self _
    simpa [hi] using punctured_box_charge_mem hP M hMpos hM B (H i) (hSub i hiS)

end ContinuousRectangleTilings.PrivateWrapper
