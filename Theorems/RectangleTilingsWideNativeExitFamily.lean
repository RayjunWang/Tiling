import Theorems.RectangleTilingsWideNativeExitSelection

/-! Allocate a finite family of widened exits on distinct late comb labels. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The complete finite family keeps count-independent transverse
apertures. Its outward travel budget is sufficient to hit one common
late phase and avoid both previous labels and every fixed exclusion. -/
theorem exists_wideNativeFixedApertureBentExitFamily {I : Type} [Fintype I]
    (banned : Fin 3 → Finset ℤ) (T pad minSpan turnMargin extra enlargement banBound : ℕ)
    (F : I → HalfOpenLatticeBox 3) (f L : I → Fin 3 → ℕ) (s : I → Fin 3 → Bool)
    (axis : I → Fin 3) (cut : I → ℤ)
    (hT : 0 < T) (hBanned : ∀ j, (banned j).card ≤ banBound)
    (hAxis : ∀ t, axis t ≠ 2)
    (hFit : ∀ t j, j ≠ axis t → openCornerNativeOffset T pad (axis t) j + 7 * T + pad ≤ f t j)
    (hCut : ∀ t, (f t (openCornerTurnAxis (axis t)) : ℤ) ≤ cut t)
    (hBudget : minSpan + (banBound + Fintype.card I + 1) *
      (4 * wideNativeGridScale T enlargement) + 3 * T ≤ extra) :
    let count := (banBound + Fintype.card I + 1) * (8 * enlargement + 1)
    let J := Fin (count + Fintype.card I)
    ∃ X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra (F t) (f t) (L t) (s t) (axis t) (cut t),
      ∃ coarse : I → Site 3,
        (∀ t j, j ≠ (2 : Fin 3) → (X t).far j = wideNativeFineLabel enlargement (coarse t j) ∧
          (X t).far j ∉ banned j) ∧
        ∀ j ≠ (2 : Fin 3), Function.Injective (fun t => coarse t j) := by
  classical
  intro count J
  let Local (t : I) := FixedApertureBentExit J banned T pad minSpan turnMargin extra
    (F t) (f t) (L t) (s t) (axis t) (cut t)
  have place (t : I) (used : Fin 3 → Finset ℤ) (hUsed : ∀ j, (used j).card ≤ Fintype.card I) :
      ∃ (X : Local t) (coarse : Site 3),
        ∀ j ≠ (2 : Fin 3), X.far j = wideNativeFineLabel enlargement (coarse j) ∧ X.far j ∉ banned j ∪ used j := by
    let Ban (j : Fin 3) := banned j ∪ used j
    have hCard (j : Fin 3) : (Ban j).card ≤ (banned j).card + Fintype.card I :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left (hUsed j) _)
    have hCount (j : Fin 3) : (Ban j).card + 1 ≤ banBound + Fintype.card I + 1 :=
      Nat.add_le_add_right ((hCard j).trans (Nat.add_le_add_right (hBanned j) _)) _
    have hSlots (j : Fin 3) (_hj : j ≠ 2) :
        ((Ban j).card + 1) * (8 * enlargement + 1) ≤ (Ban j).card + Fintype.card (Fin count) + 1 := by
      have h := Nat.mul_le_mul_right (8 * enlargement + 1) (hCount j)
      rw [Fintype.card_fin]
      change _ ≤ (Ban j).card + count + 1
      omega
    have hBudget' : minSpan + ((Ban (axis t)).card + 1) * (4 * wideNativeGridScale T enlargement) + 3 * T ≤ extra := by
      have h := Nat.mul_le_mul_right (4 * wideNativeGridScale T enlargement) (hCount (axis t))
      exact (Nat.add_le_add_right (Nat.add_le_add_left h _) _).trans hBudget
    obtain ⟨old, _, _, hOld⟩ := exists_fixedApertureStackedExit (F t) (f t) (L t) (s t)
      (axis t) T pad minSpan (minSpan + 4 * T + 3 * T) hT ∅ (by simp) (hFit t)
    obtain ⟨Y, coarse, _, hY⟩ := exists_wideNativeFixedApertureBentExit (J := Fin count)
      Ban T pad minSpan turnMargin extra enlargement (F t) (f t) (L t) (s t) (axis t) (cut t)
      old hT (hAxis t) hOld (hCut t) hSlots hBudget'
    have hFinish (j : Fin 3) : (Ban j).card + Fintype.card (Fin count) + 1 ≤
        (banned j).card + Fintype.card J + 1 := by
      change _ ≤ (banned j).card + Fintype.card (Fin (count + Fintype.card I)) + 1
      simp only [Fintype.card_fin]
      have h := hCard j
      omega
    have tighten (j : Fin 3) (m : ℕ) :
        m + ((Ban j).card + Fintype.card (Fin count) + 1) * (4 * T) ≤
          m + ((banned j).card + Fintype.card J + 1) * (4 * T) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (hFinish j)) _
    let X : Local t :=
      ⟨Y.native, Y.far, Y.turn, Y.transverse, Y.same,
        Y.span_lt.trans_le (tighten _ _), Y.turn_min, Y.turn_lt.trans_le (tighten _ _),
        Y.turn_plane, Y.turn_width⟩
    exact ⟨X, coarse, hY⟩
  have build (S : Finset I) : ∃ (X : ∀ t, Local t) (coarse : I → Site 3),
      (∀ t ∈ S, ∀ j ≠ (2 : Fin 3),
        (X t).far j = wideNativeFineLabel enlargement (coarse t j) ∧ (X t).far j ∉ banned j) ∧
      (∀ j ≠ (2 : Fin 3), (S : Set I).InjOn (fun t => (X t).far j)) := by
    induction S using Finset.induction_on with
    | empty =>
      have h0 (t : I) : Nonempty (Local t) := by
        obtain ⟨Y, _, _⟩ := place t (fun _ => ∅) (by simp)
        exact ⟨Y⟩
      exact ⟨fun t => Classical.choice (h0 t), fun _ => 0, by simp, by simp⟩
    | @insert t S ht ih =>
      obtain ⟨X, coarse, hSafe, hInj⟩ := ih
      let used (j : Fin 3) := S.image (fun u => (X u).far j)
      have hUsed (j : Fin 3) : (used j).card ≤ Fintype.card I :=
        Finset.card_image_le.trans (Finset.card_le_univ S)
      obtain ⟨Y, c, hY⟩ := place t used hUsed
      let next := Function.update X t Y
      let coarse' := Function.update coarse t c
      have hNew (j : Fin 3) (hj : j ≠ 2) :
          Y.far j = wideNativeFineLabel enlargement (c j) ∧ Y.far j ∉ banned j :=
        ⟨(hY j hj).1, fun h => (hY j hj).2 (Finset.mem_union_left _ h)⟩
      refine ⟨next, coarse', ?_, ?_⟩
      · intro u hu j hj
        rcases Finset.mem_insert.mp hu with rfl | hu
        · simpa [next, coarse'] using hNew j hj
        · have he : u ≠ t := fun h => ht (h ▸ hu)
          simpa [next, coarse', Function.update_of_ne he] using hSafe u hu j hj
      · intro j hj u hu v hv hSame
        change u ∈ insert t S at hu
        change v ∈ insert t S at hv
        have hApart (w : I) (hw : w ∈ S) : Y.far j ≠ (X w).far j := by
          intro he
          exact (hY j hj).2 (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨w, hw, he.symm⟩))
        rcases Finset.mem_insert.mp hu with hu | hu
        · subst u
          rcases Finset.mem_insert.mp hv with hv | hv
          · exact hv.symm
          · have he : v ≠ t := fun h => ht (h ▸ hv)
            exact (hApart v hv (by simpa [next, Function.update_of_ne he] using hSame)).elim
        · rcases Finset.mem_insert.mp hv with hv | hv
          · subst v
            have he : u ≠ t := fun h => ht (h ▸ hu)
            exact (hApart u hu (by simpa [next, Function.update_of_ne he] using hSame.symm)).elim
          · have he : u ≠ t := fun h => ht (h ▸ hu)
            have hf : v ≠ t := fun h => ht (h ▸ hv)
            exact hInj j hj hu hv (by simpa [next, Function.update_of_ne he, Function.update_of_ne hf] using hSame)
  obtain ⟨X, coarse, hSafe, hInj⟩ := build Finset.univ
  refine ⟨X, coarse, fun t => hSafe t (Finset.mem_univ _), ?_⟩
  intro j hj u v hSame
  apply hInj j hj (Finset.mem_univ _) (Finset.mem_univ _)
  change (X u).far j = (X v).far j
  change coarse u j = coarse v j at hSame
  rw [(hSafe u (Finset.mem_univ _) j hj).1, (hSafe v (Finset.mem_univ _) j hj).1, hSame]

end ContinuousRectangleTilings
