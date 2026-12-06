import Theorems.RectangleTilingsActualArrayWord

/-! Move all original height updates into one simultaneous array step. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

def Atom.heightResidue (M : ℕ+) (a : Atom P) : Atom P :=
  { a with height := a.height % (M : ℕ) }

theorem Atom.heightResidue_update (M : ℕ+) (i : Fin 4) (a : Atom P) :
    (heightUpdate i a).heightResidue M = (heightUpdate i (a.heightResidue M)).heightResidue M := by
  apply Atom.ext
  · rfl
  · rfl
  · change (a.height + (a.tile.val i : ℕ)) % (M : ℕ) =
      (a.height % (M : ℕ) + (a.tile.val i : ℕ)) % (M : ℕ)
    calc
      _ = (a.height % (M : ℕ) + (a.tile.val i : ℕ) % (M : ℕ)) % (M : ℕ) := Nat.add_mod _ _ _
      _ = _ := by
        have h := Nat.add_mod (a.height % (M : ℕ)) (a.tile.val i : ℕ) (M : ℕ)
        simpa only [Nat.mod_mod] using h.symm

theorem neutralRow_heightResidue (M : ℕ+) (i : Fin 4) (row : Multiset (Atom P)) (height : ℕ)
    (hHeight : ∀ a ∈ row, a.height = height) (hZero : inventoryCharge M i row = 0) :
    inventoryCharge M i (row.map (Atom.heightResidue M)) = 0 := by
  rw [inventoryCharge_at_literal_height M i _ (height % (M : ℕ))]
  · by_cases h : height = 0
    · simp [h, geometricFactor]
    · have he : height - 1 + 1 = height := by omega
      have hh := neutral_inventory_heightRow M i row hZero (height - 1)
      rw [he] at hh
      have hRow : row.filter (fun a => a.height = height) = row :=
        Multiset.filter_eq_self.mpr hHeight
      rw [hRow] at hh
      change (Multiset.map (footprintCharge M i) row).sum = 0 at hh
      have hSum : ((row.map (Atom.heightResidue M)).map (footprintCharge M i)).sum =
          (row.map (footprintCharge M i)).sum := by
        rw [Multiset.map_map]
        rfl
      rw [hSum, hh, map_zero, zero_mul]
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
    change b.height % (M : ℕ) = height % (M : ℕ)
    rw [hHeight b hb]

/-- All individual up-moves may be executed simultaneously on fresh
copies. Neutral old operations telescope after reducing their heights
modulo the common period. The source height of every move is below
that period, independent of how many moves are needed. -/
theorem HeightGroupedArrayPath.exists_parallel_updates {M : ℕ+} {i : Fin 4} {s t : Multiset (Atom P)}
    (h : HeightGroupedArrayPath M i s t) :
    ∃ U : Multiset (Atom P),
      (∀ a ∈ U, a.height < (M : ℕ)) ∧
      inventoryCharge M i (s.map (Atom.heightResidue M)) +
        inventoryCharge M i (U.map (fun a => (heightUpdate i a).heightResidue M)) =
      inventoryCharge M i (t.map (Atom.heightResidue M)) + inventoryCharge M i U := by
  induction h with
  | refl => exact ⟨0, by simp, by simp⟩
  | tail _ hstep ih =>
    obtain ⟨U, hBound, hU⟩ := ih
    cases hstep with
    | birth context row k hk hZero =>
      refine ⟨U, hBound, ?_⟩
      rw [Multiset.map_add, map_add, neutralRow_heightResidue M i row k hk hZero, add_zero]
      exact hU
    | death context row k hk hZero =>
      refine ⟨U, hBound, ?_⟩
      rw [Multiset.map_add, map_add, neutralRow_heightResidue M i row k hk hZero, add_zero] at hU
      exact hU
    | upward context a =>
      let b := a.heightResidue M
      refine ⟨U + {b}, ?_, ?_⟩
      · intro p hp
        rw [Multiset.mem_add, Multiset.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact hBound p hp
        · exact Nat.mod_lt _ M.pos
      · simp only [Multiset.map_add, Multiset.map_singleton, map_add, b] at hU ⊢
        rw [← Atom.heightResidue_update]
        linear_combination hU

end ContinuousRectangleTilings.ProjectedArray

