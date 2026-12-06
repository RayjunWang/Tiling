import Theorems.RectangleTilingsNativeLeadLaneClearance

/-! Choose actual late normal labels after the native guards are frozen. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The early transverse labels stay fixed. The actual late room and
the entire lead stay in their assigned physical neighborhoods while
the normal label avoids the frozen list and all previously chosen
normal labels. The local reach is bounded before the allocation. -/
theorem exists_nativeWideLeadRoomFamily_avoiding {I : Type} [Fintype I]
    (guard R : I → HalfOpenLatticeBox 3) (T minimum : ℕ)
    (old : I → Site 3) (reflected : I → Bool) (used : Finset ℤ)
    (hT : 0 < T) (hNest : ∀ i, (R i).IsNestedIn (guard i))
    (hTangent : ∀ i j, j ≠ (2 : Fin 3) →
      (guard i).lower j ≤ (placedGridRoom T (old i)).lower j ∧
      (placedGridRoom T (old i)).upper j ≤ (guard i).upper j)
    (hDepth : ∀ i, let reach := ((minimum + (used.card + Fintype.card I + 1) * (4 * T) + 3 * T : ℕ) : ℤ)
      if reflected i then reach ≤ (R i).lower 2 - (guard i).lower 2
      else reach ≤ (guard i).upper 2 - (R i).upper 2) :
    ∃ q : I → Site 3, Function.Injective (fun i => q i 2) ∧ ∀ i,
      q i 2 ∉ used ∧
      (∀ j ≠ (2 : Fin 3), q i j = old i j) ∧
      (placedGridRoom T (q i)).IsNestedIn (guard i) ∧
      (nativeWideLeadTube (R i) T (q i) (reflected i) false).IsNestedIn (guard i) ∧
      (minimum : ℤ) ≤ (nativeWideLeadEnds (R i) T (q i) (reflected i)).2 -
        (nativeWideLeadEnds (R i) T (q i) (reflected i)).1 := by
  classical
  let Local (i : I) (q : Site 3) :=
    q 2 ∉ used ∧ (∀ j ≠ (2 : Fin 3), q j = old i j) ∧
      (placedGridRoom T q).IsNestedIn (guard i) ∧
      (nativeWideLeadTube (R i) T q (reflected i) false).IsNestedIn (guard i) ∧
      (minimum : ℤ) ≤ (nativeWideLeadEnds (R i) T q (reflected i)).2 -
        (nativeWideLeadEnds (R i) T q (reflected i)).1
  have place (i : I) (previous : Finset ℤ) (hCount : previous.card ≤ Fintype.card I) :
      ∃ q, Local i q ∧ q 2 ∉ previous := by
    let ban := used ∪ previous
    have hn : ban.card ≤ used.card + Fintype.card I :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left hCount _)
    have hBound : minimum + (ban.card + 1) * (4 * T) + 3 * T ≤
        minimum + (used.card + Fintype.card I + 1) * (4 * T) + 3 * T :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right hn _)) _) _
    have hDepth' : let reach := ((minimum + (ban.card + 1) * (4 * T) + 3 * T : ℕ) : ℤ)
      if reflected i then reach ≤ (R i).lower 2 - (guard i).lower 2
      else reach ≤ (guard i).upper 2 - (R i).upper 2 := by
      have h := hDepth i
      cases hs : reflected i <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h ⊢
      all_goals exact (Int.ofNat_le.mpr hBound).trans h
    obtain ⟨q, hq, hSame, hR, hTube, hLength⟩ :=
      exists_nativeWideLeadRoom_in_ambient (guard i) (R i) T minimum (old i) (reflected i) ban
        hT (hNest i) (hTangent i) hDepth'
    exact ⟨q, ⟨fun h => hq (Finset.mem_union_left _ h), hSame, hR, hTube, hLength⟩,
      fun h => hq (Finset.mem_union_right _ h)⟩
  have build (S : Finset I) : ∃ q : I → Site 3,
      (S : Set I).InjOn (fun i => q i 2) ∧ ∀ i ∈ S, Local i (q i) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun i => old i, by simp, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨q, hInj, hLocal⟩ := ih
      let used' := S.image (fun i => q i 2)
      obtain ⟨p, hp, hpNew⟩ := place i used' (Finset.card_image_le.trans (Finset.card_le_univ S))
      let next := Function.update q i p
      refine ⟨next, ?_, ?_⟩
      · intro u hu v hv hSame
        change u ∈ insert i S at hu
        change v ∈ insert i S at hv
        have hApart (u : I) (hS : u ∈ S) : p 2 ≠ q u 2 :=
          fun he => hpNew (Finset.mem_image.mpr ⟨u, hS, he.symm⟩)
        rcases Finset.mem_insert.mp hu with hu | hu
        · subst u
          rcases Finset.mem_insert.mp hv with hv | hv
          · exact hv.symm
          · have hne : v ≠ i := fun h => hi (h ▸ hv)
            exact (hApart v hv (by simpa [next, Function.update_of_ne hne] using hSame)).elim
        · rcases Finset.mem_insert.mp hv with hv | hv
          · subst v
            have hne : u ≠ i := fun h => hi (h ▸ hu)
            exact (hApart u hu (by simpa [next, Function.update_of_ne hne] using hSame.symm)).elim
          · have hU : u ≠ i := fun h => hi (h ▸ hu)
            have hV : v ≠ i := fun h => hi (h ▸ hv)
            exact hInj hu hv (by simpa [next, Function.update_of_ne hU, Function.update_of_ne hV] using hSame)
      · intro u hu
        rcases Finset.mem_insert.mp hu with hu | hu
        · subst u
          simpa [next] using hp
        · have hne : u ≠ i := fun h => hi (h ▸ hu)
          simpa [next, Function.update_of_ne hne] using hLocal u hu
  obtain ⟨q, hInj, hLocal⟩ := build Finset.univ
  exact ⟨q, (fun _ _ h => hInj (Finset.mem_univ _) (Finset.mem_univ _) h),
    fun i => hLocal i (Finset.mem_univ _)⟩

end ContinuousRectangleTilings
