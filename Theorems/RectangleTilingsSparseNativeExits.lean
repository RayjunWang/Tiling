import Theorems.RectangleTilingsBentExitFamily

/-! Private far labels with a later prescribed separation. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

def nativeCandidateCopies (n clearance : ℕ) : ℕ :=
  2 * n * (2 * clearance + 1) + 1

/-- Two bounded forbidden intervals per previous terminal leave one
candidate when each of the two coordinates is injective in the list. -/
theorem exists_sparse_native_label_choice {I : Type*} [Fintype I]
    (clearance : ℕ) (label : I → Fin (nativeCandidateCopies (Fintype.card I) clearance) → Site 3)
    (hInj : ∀ t j, j ≠ (2 : Fin 3) → Function.Injective fun k => label t k j) :
    ∃ pick : I → Fin (nativeCandidateCopies (Fintype.card I) clearance),
      Pairwise fun t u => ∀ j ≠ (2 : Fin 3),
      (clearance : ℤ) < |label t (pick t) j - label u (pick u) j| := by
  classical
  let N := nativeCandidateCopies (Fintype.card I) clearance
  let k0 : Fin N := ⟨0, by dsimp [N, nativeCandidateCopies]; omega⟩
  have pass (S : Finset I) : ∃ pick : I → Fin N,
      (S : Set I).Pairwise fun t u => ∀ j ≠ (2 : Fin 3),
        (clearance : ℤ) < |label t (pick t) j - label u (pick u) j| := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => k0, by simp⟩
    | @insert t S ht ih =>
      obtain ⟨old, hOld⟩ := ih
      let forbidden (u : I) (j : Fin 2) : Finset (Fin N) :=
        Finset.univ.filter fun k => |label t k j.castSucc - label u (old u) j.castSucc| ≤ (clearance : ℤ)
      have hBnd (u : I) (j : Fin 2) : (forbidden u j).card ≤ 2 * clearance + 1 := by
        let c := label u (old u) j.castSucc
        have hm : Set.MapsTo (fun k => label t k j.castSucc) (forbidden u j : Set (Fin N))
            (Finset.Icc (c - (clearance : ℤ)) (c + (clearance : ℤ)) : Set ℤ) := by
          intro k hk
          have h := abs_le.mp (Finset.mem_filter.mp hk).2
          apply Finset.mem_Icc.mpr
          change -((clearance : ℕ) : ℤ) ≤ label t k j.castSucc - c ∧
            label t k j.castSucc - c ≤ (clearance : ℤ) at h
          change c - (clearance : ℤ) ≤ label t k j.castSucc ∧
            label t k j.castSucc ≤ c + (clearance : ℤ)
          exact ⟨by omega, by omega⟩
        have hj : j.castSucc ≠ (2 : Fin 3) := by fin_cases j <;> decide
        have h := Finset.card_le_card_of_injOn (fun k => label t k j.castSucc) hm (hInj t _ hj).injOn
        rw [Int.card_Icc] at h
        have he : (c + (clearance : ℤ) + 1 - (c - (clearance : ℤ))).toNat = 2 * clearance + 1 := by omega
        exact h.trans (le_of_eq he)
      let used := (S ×ˢ (Finset.univ : Finset (Fin 2))).biUnion fun q => forbidden q.1 q.2
      have hSize : used.card ≤ 2 * Fintype.card I * (2 * clearance + 1) := calc
        _ ≤ ∑ q ∈ S ×ˢ (Finset.univ : Finset (Fin 2)), (forbidden q.1 q.2).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ S ×ˢ (Finset.univ : Finset (Fin 2)), (2 * clearance + 1) :=
          Finset.sum_le_sum (fun q _ => hBnd q.1 q.2)
        _ = 2 * S.card * (2 * clearance + 1) := by simp [Nat.mul_comm 2 S.card]
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Finset.card_le_univ S))
      have hLess : used.card < (Finset.univ : Finset (Fin N)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        change used.card < 2 * Fintype.card I * (2 * clearance + 1) + 1
        omega
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hLess
      have hSep (u : I) (hu : u ∈ S) (j : Fin 3) (hj : j ≠ 2) :
          (clearance : ℤ) < |label t k j - label u (old u) j| := by
        obtain ⟨j', rfl⟩ : ∃ j' : Fin 2, j'.castSucc = j := by
          fin_cases j
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact (hj rfl).elim
        by_contra! hc
        exact hk (Finset.mem_biUnion.mpr ⟨(u, j'), Finset.mem_product.mpr ⟨hu, Finset.mem_univ _⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩)
      refine ⟨Function.update old t k, ?_⟩
      intro u hu v hv huv j hj
      rcases Finset.mem_insert.mp hu with rfl | hUS
      · rcases Finset.mem_insert.mp hv with rfl | hVS
        · exact (huv rfl).elim
        · simpa only [Function.update_self, Function.update_of_ne huv.symm] using hSep v hVS j hj
      · rcases Finset.mem_insert.mp hv with rfl | hVS
        · simpa only [Function.update_self, Function.update_of_ne huv, abs_sub_comm] using hSep u hUS j hj
        · have hut : u ≠ t := fun h => ht (h ▸ hUS)
          have hvt : v ≠ t := fun h => ht (h ▸ hVS)
          simpa only [Function.update_of_ne hut, Function.update_of_ne hvt] using hOld hUS hVS huv j hj
  obtain ⟨pick, h⟩ := pass Finset.univ
  exact ⟨pick, fun _ _ hne => h (Finset.mem_univ _) (Finset.mem_univ _) hne⟩

/-- Choose actual private bent exits with room for later wide landing
boxes. Only their number of trial labels and outgoing span bounds grow
with the requested label separation. -/
theorem exists_sparse_fixedApertureBentExitFamily {I : Type} [Fintype I]
    (banned : Fin 3 → Finset ℤ) (T fat minSpan turnMargin extra clearance : ℕ) (hT : 0 < T)
    (F : I → HalfOpenLatticeBox 3) (f L : I → Fin 3 → ℕ) (s : I → Fin 3 → Bool)
    (axis : I → Fin 3) (cut : I → ℤ) (hAxis : ∀ t, axis t ≠ 2)
    (hCut : ∀ t, (f t (openCornerTurnAxis (axis t)) : ℤ) ≤ cut t)
    (hFit : ∀ t j, j ≠ axis t →
      openCornerNativeOffset T fat (axis t) j + 7 * T + fat ≤ f t j) :
    let J := I × Fin (nativeCandidateCopies (Fintype.card I) clearance)
    (∀ t, minSpan + ((banned (axis t)).card + Fintype.card J + 1) * (4 * T) + 3 * T ≤ extra) →
    ∃ X : ∀ t, FixedApertureBentExit J banned T fat minSpan turnMargin extra
        (F t) (f t) (L t) (s t) (axis t) (cut t),
      (∀ t j, j ≠ (2 : Fin 3) → (X t).far j ∉ banned j) ∧
      Pairwise fun t u => ∀ j ≠ (2 : Fin 3),
        (clearance : ℤ) < |(X t).far j - (X u).far j| := by
  intro J hBudget
  obtain ⟨Y, hInj, hSafe⟩ := exists_fixedApertureBentExitFamily banned T fat minSpan turnMargin extra hT
    (F ∘ Prod.fst : J → _) (f ∘ Prod.fst) (L ∘ Prod.fst) (s ∘ Prod.fst)
    (axis ∘ Prod.fst) (cut ∘ Prod.fst) (fun p => hAxis p.1)
    (fun p => hCut p.1) (fun p => hBudget p.1) (fun p j => hFit p.1 j)
  obtain ⟨pick, hp⟩ := exists_sparse_native_label_choice clearance (fun t k => (Y (t, k)).far)
    (fun t j hj _ _ h => congrArg Prod.snd (hInj j hj h))
  exact ⟨fun t => Y (t, pick t), fun t j hj => hSafe (t, pick t) j hj, hp⟩

end ContinuousRectangleTilings
