import Theorems.RectangleTilingsControlledRegularEnclosures

/-! Sparse fat cuts from literal regular-grid enclosure endpoints. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem regularIntervalCut_gap (start : ℤ) (width C k l : ℕ) (hC : 0 < C)
    (hk : k ≤ width / C) (hl : l ≤ width / C) (hkl : k < l) :
    (C : ℤ) ≤ regularIntervalCut start width C l - regularIntervalCut start width C k := by
  have hWidth := (regularIntervalCut_width start width C k hC (hkl.trans_le hl)).1
  have hMono := (regularIntervalCut_strictMonoOn start width C hC).monotoneOn
    (Nat.succ_le_of_lt (hkl.trans_le hl)) hl (Nat.succ_le_of_lt hkl)
  change regularIntervalCut start width C (k + 1) ≤ regularIntervalCut start width C l at hMono
  omega

def HasRegularEndpoints {d : ℕ} (B : HalfOpenLatticeBox d) (C : ℕ) (R : HalfOpenLatticeBox d) : Prop :=
  ∀ j, ∃ lo ≤ regularBoxWidth B j / C, ∃ hi ≤ regularBoxWidth B j / C,
    R.lower j = regularIntervalCut (B.lower j) (regularBoxWidth B j) C lo ∧
      R.upper j = regularIntervalCut (B.lower j) (regularBoxWidth B j) C hi

theorem regularBoxEnclosure_hasRegularEndpoints {d : ℕ} (B : HalfOpenLatticeBox d) (C : ℕ)
    (lo hi : Fin d → ℕ) (hlo : ∀ j, lo j ≤ regularBoxWidth B j / C)
    (hhi : ∀ j, hi j ≤ regularBoxWidth B j / C) : HasRegularEndpoints B C (regularBoxEnclosure B C lo hi) :=
  fun j => ⟨lo j, hlo j, hi j, hhi j, rfl, rfl⟩

def sparseRegularEndpointLevels {d : ℕ} {ι : Type*} (B : HalfOpenLatticeBox d)
    (I : Finset ι) (R : ι → HalfOpenLatticeBox d) (j : Fin d) : Finset ℤ :=
  insert (B.lower j) (insert (B.upper j) (I.image (fun r => (R r).lower j) ∪ I.image (fun r => (R r).upper j)))

theorem sparseRegularEndpointLevels_card {d : ℕ} {ι : Type*} (B : HalfOpenLatticeBox d)
    (I : Finset ι) (R : ι → HalfOpenLatticeBox d) (j : Fin d) :
    (sparseRegularEndpointLevels B I R j).card ≤ 2 * I.card + 2 := by
  classical
  have h0 := Finset.card_insert_le (B.lower j)
    (insert (B.upper j) (I.image (fun r => (R r).lower j) ∪ I.image (fun r => (R r).upper j)))
  have h1 := Finset.card_insert_le (B.upper j) (I.image (fun r => (R r).lower j) ∪ I.image (fun r => (R r).upper j))
  have h2 := Finset.card_union_le (I.image (fun r => (R r).lower j)) (I.image (fun r => (R r).upper j))
  have h3 : (I.image (fun r => (R r).lower j)).card ≤ I.card := Finset.card_image_le
  have h4 : (I.image (fun r => (R r).upper j)).card ≤ I.card := Finset.card_image_le
  change (insert (B.lower j) (insert (B.upper j)
    (I.image (fun r => (R r).lower j) ∪ I.image (fun r => (R r).upper j)))).card ≤ _
  omega

theorem sparseRegularEndpointLevels_are_cuts {d C : ℕ} {ι : Type*} (hC : 0 < C)
    (B : HalfOpenLatticeBox d) (I : Finset ι) (R : ι → HalfOpenLatticeBox d)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (hR : ∀ r ∈ I, HasRegularEndpoints B C (R r)) :
    ∀ j x, x ∈ sparseRegularEndpointLevels B I R j →
      ∃ k ≤ regularBoxWidth B j / C, x = regularIntervalCut (B.lower j) (regularBoxWidth B j) C k := by
  intro j x hx
  simp only [sparseRegularEndpointLevels, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
  rcases hx with rfl | rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · exact ⟨0, Nat.zero_le _, (regularIntervalCut_start _ _ _ hC (regularBoxWidth_ge B C hB j)).symm⟩
  · refine ⟨regularBoxWidth B j / C, le_rfl, ?_⟩
    rw [regularIntervalCut_end, regularBoxWidth_cast B C hB j]
    omega
  · obtain ⟨lo, hlo, hi, hhi, hl, hh⟩ := hR r hr j
    exact ⟨lo, hlo, hl⟩
  · obtain ⟨lo, hlo, hi, hhi, hl, hh⟩ := hR r hr j
    exact ⟨hi, hhi, hh⟩

/-- Only actual enclosure endpoints are retained. Thus the number of
cuts is independent of all rod lengths and ambient side lengths, while
their fat spacing is proved from the regular-grid construction. -/
theorem exists_sparseRegularEndpointCuts {d C : ℕ} {ι : Type*} (hC : 0 < C)
    (B : HalfOpenLatticeBox d) (I : Finset ι) (R : ι → HalfOpenLatticeBox d)
    (N : ℕ) (hN : I.card ≤ N)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (hR : ∀ r ∈ I, HasRegularEndpoints B C (R r)) :
    ∃ levels : Fin d → Finset ℤ,
      (∀ j, (levels j).card ≤ 2 * N + 2) ∧
      (∀ j, B.lower j ∈ levels j ∧ B.upper j ∈ levels j) ∧
      (∀ r ∈ I, ∀ j, (R r).lower j ∈ levels j ∧ (R r).upper j ∈ levels j) ∧
      ∀ j x y, x ∈ levels j → y ∈ levels j → x < y → (C : ℤ) ≤ y - x := by
  classical
  refine ⟨sparseRegularEndpointLevels B I R, ?_, ?_, ?_, ?_⟩
  · intro j
    exact (sparseRegularEndpointLevels_card B I R j).trans (by omega)
  · intro j
    simp [sparseRegularEndpointLevels]
  · intro r hr j
    simp only [sparseRegularEndpointLevels, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    exact ⟨Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩)), Or.inr (Or.inr (Or.inr ⟨r, hr, rfl⟩))⟩
  · intro j x y hx hy hxy
    obtain ⟨k, hk, rfl⟩ := sparseRegularEndpointLevels_are_cuts hC B I R hB hR j x hx
    obtain ⟨l, hl, rfl⟩ := sparseRegularEndpointLevels_are_cuts hC B I R hB hR j y hy
    have hkl : k < l := by
      by_contra! h
      have hm := (regularIntervalCut_strictMonoOn (B.lower j) (regularBoxWidth B j) C hC).monotoneOn hl hk h
      omega
    exact regularIntervalCut_gap _ _ _ _ _ hC hk hl hkl

end ContinuousRectangleTilings
