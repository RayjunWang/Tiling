import Theorems.RectangleTilingsArrayInventory

/-!
# Fixed-height positive array operations

Each neutral polynomial inventory splits into neutral rows of a single
literal height. This refines the algebraic path to precisely the kinds
of neutral regions used by the geometric array movie.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

inductive HeightGroupedArrayStep (M : ℕ+) (i : Fin 4) :
    Multiset (Atom P) → Multiset (Atom P) → Prop
  | birth (context row : Multiset (Atom P)) (k : ℕ)
      (hheight : ∀ a ∈ row, a.height = k) (hzero : inventoryCharge M i row = 0) :
      HeightGroupedArrayStep M i context (context + row)
  | death (context row : Multiset (Atom P)) (k : ℕ)
      (hheight : ∀ a ∈ row, a.height = k) (hzero : inventoryCharge M i row = 0) :
      HeightGroupedArrayStep M i (context + row) context
  | upward (context : Multiset (Atom P)) (a : Atom P) :
      HeightGroupedArrayStep M i (context + {a}) (context + {heightUpdate i a})

abbrev HeightGroupedArrayPath (M : ℕ+) (i : Fin 4) :=
  Relation.ReflTransGen (HeightGroupedArrayStep (P := P) M i)

theorem inventoryCharge_at_literal_height (M : ℕ+) (i : Fin 4) (row : Multiset (Atom P)) (k : ℕ)
    (hk : ∀ a ∈ row, a.height = k) :
    inventoryCharge M i row =
      Polynomial.C ((row.map (footprintCharge M i)).sum) * geometricFactor Polynomial.X k := by
  induction row using Multiset.induction_on with
  | empty => simp
  | cons a row ih =>
    have ha : a.height = k := hk a (Multiset.mem_cons_self _ _)
    have ht : ∀ b ∈ row, b.height = k := fun b hb => hk b (Multiset.mem_cons_of_mem hb)
    rw [← Multiset.singleton_add, map_add]
    rw [ih ht]
    simp only [inventoryCharge, multisetInventoryCharge_singleton, Multiset.map_add,
      Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton, map_add, add_mul, atomCharge, ha]

theorem neutral_filter_height (M : ℕ+) (i : Fin 4) (s : Multiset (Atom P)) (k : ℕ)
    (hs : inventoryCharge M i s = 0) :
    inventoryCharge M i (s.filter fun a => a.height = k) = 0 := by
  rw [inventoryCharge_at_literal_height M i _ k (fun a ha => (Multiset.mem_filter.mp ha).2)]
  cases k with
  | zero => simp [geometricFactor]
  | succ k =>
    rw [neutral_inventory_heightRow M i s hs k]
    simp
/-- Neutral births and deaths are sequences of single-height neutral operations. -/
theorem neutral_heightGrouped_paths (M : ℕ+) (i : Fin 4)
    (s context : Multiset (Atom P)) (hs : inventoryCharge M i s = 0) :
    HeightGroupedArrayPath M i context (context + s) ∧
      HeightGroupedArrayPath M i (context + s) context := by
  have hpaths (n : ℕ) : ∀ (s context : Multiset (Atom P)), s.card = n →
      inventoryCharge M i s = 0 →
      HeightGroupedArrayPath M i context (context + s) ∧ HeightGroupedArrayPath M i (context + s) context := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s context hn hs
      by_cases he : s = 0
      · subst s
        simp only [add_zero]
        exact ⟨.refl, .refl⟩
      · obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero he
        let row := s.filter (fun b => b.height = a.height)
        let rest := s.filter (fun b => b.height ≠ a.height)
        have hsplit : row + rest = s := Multiset.filter_add_not _ _
        have hrowHeight : ∀ b ∈ row, b.height = a.height :=
          fun _ hb => (Multiset.mem_filter.mp hb).2
        have hrowZero := neutral_filter_height M i s a.height hs
        have hrowMem : a ∈ row := Multiset.mem_filter.mpr ⟨ha, rfl⟩
        have hrowPos : 0 < row.card := Nat.pos_of_ne_zero (fun hzero => by
          have he := Multiset.card_eq_zero.mp hzero
          simp [he] at hrowMem)
        have hcard := congrArg Multiset.card hsplit
        rw [Multiset.card_add, hn] at hcard
        have hlt : rest.card < n := by omega
        have hrest : inventoryCharge M i rest = 0 := by
          have hsum := congrArg (inventoryCharge M i) hsplit
          change inventoryCharge M i (row + rest) = inventoryCharge M i s at hsum
          rw [map_add, hrowZero, zero_add, hs] at hsum
          exact hsum
        have htail := ih rest.card hlt rest (context + row) rfl hrest
        rw [← hsplit, ← add_assoc]
        exact ⟨(Relation.ReflTransGen.single (.birth _ _ _ hrowHeight hrowZero)).trans htail.1,
          htail.2.tail (.death _ _ _ hrowHeight hrowZero)⟩
  exact hpaths s.card s context rfl hs

theorem ArrayPath.to_heightGrouped {M : ℕ+} {i : Fin 4} {x y : Multiset (Atom P)}
    (h : ArrayPath M i x y) : HeightGroupedArrayPath M i x y := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    cases hstep with
    | birth context row hzero => exact ih.trans (neutral_heightGrouped_paths M i row _ hzero).1
    | death context row hzero => exact ih.trans (neutral_heightGrouped_paths M i row _ hzero).2
    | forward context a b he =>
      obtain ⟨x, y, hxy, rfl, rfl⟩ := he
      change y = heightUpdate i x at hxy
      subst y
      exact ih.tail (.upward context x)

end ContinuousRectangleTilings.ProjectedArray
