import Theorems.RectangleTilingsRegularCombShelves
import Theorems.RectangleTilingsNativeWideLeadGap

/-! Reserve actual regular comb terminals inside prescribed array compartments. -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Every local candidate list has enough labels to avoid all chosen
earlier labels. The prescribed lists may differ between requests. -/
theorem exists_injectiveLabels_from_localPools {ι : Type} [Fintype ι]
    (pool : ι → Finset ℤ) (hCard : ∀ i, Fintype.card ι ≤ (pool i).card) :
    ∃ x : ι → ℤ, Function.Injective x ∧ ∀ i, x i ∈ pool i := by
  classical
  have pass (S : Finset ι) : ∃ x : ι → ℤ, (S : Set ι).InjOn x ∧ ∀ i ∈ S, x i ∈ pool i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨x, hInj, hOld⟩ := ih
      have hProper : S ⊂ (Finset.univ : Finset ι) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => hi (h.symm ▸ Finset.mem_univ _)⟩
      have hLess : (S.image x).card < (pool i).card := by
        have h := Finset.card_lt_card hProper
        rw [Finset.card_univ] at h
        exact Finset.card_image_le.trans_lt (h.trans_le (hCard i))
      obtain ⟨y, hy, hNew⟩ := Finset.exists_mem_notMem_of_card_lt_card hLess
      have hDistinct (j : ι) (hj : j ∈ S) : y ≠ x j :=
        fun h => hNew (Finset.mem_image.mpr ⟨j, hj, h.symm⟩)
      refine ⟨Function.update x i y, ?_, ?_⟩
      · intro u hu v hv he
        change u ∈ insert i S at hu
        change v ∈ insert i S at hv
        rcases Finset.mem_insert.mp hu with hu | hu
        · subst u
          rcases Finset.mem_insert.mp hv with hv | hv
          · exact hv.symm
          · have hh : v ≠ i := fun h => hi (h ▸ hv)
            exact (hDistinct _ hv (by simpa [Function.update_of_ne hh] using he)).elim
        · rcases Finset.mem_insert.mp hv with hv | hv
          · subst v
            have hh : u ≠ i := fun h => hi (h ▸ hu)
            exact (hDistinct _ hu (by simpa [Function.update_of_ne hh] using he.symm)).elim
          · have hu' : u ≠ i := fun h => hi (h ▸ hu)
            have hv' : v ≠ i := fun h => hi (h ▸ hv)
            exact hInj hu hv (by simpa [Function.update_of_ne hu', Function.update_of_ne hv'] using he)
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · simpa using hy
        · have h : u ≠ i := fun h => hi (h ▸ hu)
          simpa only [Function.update_of_ne h] using hOld _ hu
  obtain ⟨x, hInj, hPool⟩ := pass Finset.univ
  exact ⟨x, fun _ _ h => hInj (Finset.mem_univ _) (Finset.mem_univ _) h, fun i => hPool i (Finset.mem_univ _)⟩

/-- Choose actual full regular grid rooms inside their own assigned
compartments, with cardinality-controlled forbidden labels and a
globally private lateral label. A compartment can be an exact array
row/column intersection with properly reserved physical margins. -/
theorem exists_regularArrayRooms_in_assignedCompartments {ι : Type} [Fintype ι]
    (B : ι → HalfOpenLatticeBox 3) (T margin : ℕ) (hT : 0 < T)
    (blocked : Fin 3 → Finset ℤ)
    (hSpace : ∀ i j, 2 * (margin : ℤ) +
      ((Fintype.card ι : ℤ) + (blocked j).card + 3) * gridPitch T ≤ (B i).upper j - (B i).lower j) :
    ∃ q : ι → Site 3,
      (Function.Injective fun i => q i 1) ∧ (∀ i j, q i j ∉ blocked j) ∧
      (∀ i j, (B i).lower j + (margin : ℤ) ≤ (placedGridRoom T (q i)).lower j ∧
        (placedGridRoom T (q i)).upper j + (margin : ℤ) ≤ (B i).upper j) ∧
      Pairwise fun i k => (placedGridRoom T (q i)).SeparatedBy (placedGridRoom T (q k)) (T : ℤ) := by
  classical
  let reserve (j : Fin 3) := Fintype.card ι + (blocked j).card + 1
  choose grid hBox hCapacity _ using fun i => exists_inwardRegularCombShelves (B i) T margin reserve hT
    (fun j => by simpa [reserve, Nat.cast_add, add_assoc] using hSpace i j)
  let pool (i : ι) (j : Fin 3) := Finset.Ico ((grid i).lower j) ((grid i).upper j) \ blocked j
  have hPool (i : ι) (j : Fin 3) : Fintype.card ι + 1 ≤ (pool i j).card := by
    have hSub : Finset.Ico ((grid i).lower j) ((grid i).upper j) ⊆ pool i j ∪ blocked j := by
      intro x hx
      by_cases h : x ∈ blocked j
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
    have h := (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
    rw [Int.card_Ico] at h
    have ha := hCapacity i j
    simp only [reserve, Nat.cast_add, Nat.cast_one] at ha
    omega
  obtain ⟨label, hInjective, hLabel⟩ := exists_injectiveLabels_from_localPools (fun i => pool i 1)
    (fun i => (Nat.le_succ _).trans (hPool i 1))
  have hChoice (i : ι) (j : Fin 3) : (pool i j).Nonempty :=
    Finset.card_pos.mp ((Nat.succ_pos _).trans_le (hPool i j))
  let q (i : ι) (j : Fin 3) : ℤ := if j = 1 then label i else (hChoice i j).choose
  have hq (i : ι) (j : Fin 3) : q i j ∈ pool i j := by
    by_cases h : j = 1
    · subst j
      simpa only [q, if_true] using hLabel i
    · simpa only [q, if_neg h] using (hChoice i j).choose_spec
  have hInj : Function.Injective fun i => q i 1 := by simpa [q] using hInjective
  refine ⟨q, hInj, fun i j => (Finset.mem_sdiff.mp (hq i j)).2, ?_, ?_⟩
  · intro i j
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (Finset.mem_sdiff.mp (hq i j)).1
    have hp : 0 < gridPitch T := by unfold gridPitch; positivity
    have hl := Int.mul_le_mul_of_nonneg_right hlo hp.le
    have hu := Int.mul_le_mul_of_nonneg_right (show q i j + 1 ≤ (grid i).upper j by omega) hp.le
    rw [add_mul, one_mul] at hu
    have hf := hBox i j
    have ht := Int.natCast_nonneg T
    simp only [placedGridRoom]
    unfold gridPitch at hp hu ⊢ hf hl
    exact ⟨by omega, by omega⟩
  · intro i k hne
    obtain h | h := lt_or_gt_of_ne (show q i 1 ≠ q k 1 from fun h => hne (hInj h))
    · exact ⟨1, Or.inl (placedGridRoom_axisGap_of_lt (q i) (q k) 1 h)⟩
    · exact ⟨1, Or.inr (placedGridRoom_axisGap_of_lt (q k) (q i) 1 h)⟩

end ContinuousRectangleTilings
