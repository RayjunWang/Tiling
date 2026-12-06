import Theorems.RectangleTilingsCapProducerFamilyGuards
import Theorems.RectangleTilingsCapRelayNeighborhoods

/-! Actual same-cap corner disjointness and two ordered end bands give
the complete same/different-corner alternatives used by cap producers. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem capProducer_corner_guard_alternative {ι : Type}
    (A : HalfOpenLatticeBox 2) (C E : ι → HalfOpenLatticeBox 2)
    (lower upperBound : ι → ℤ) (upper : ι → Bool) (reach guard : ℤ)
    (hCorner : ∀ i j, (C i).lower j = A.lower j ∨ (C i).upper j = A.upper j)
    (hPositive : ∀ i j, (C i).lower j < (C i).upper j)
    (hNear : ∀ i, NearSameCapCorner A (C i) (E i) reach)
    (hWide : ∀ j, 2 * reach + guard ≤ A.upper j - A.lower j)
    (hSameCap : ∀ i j, i ≠ j → upper i = upper j → Disjoint (C i).finsetCells (C j).finsetCells)
    (hEndBands : ∀ i j, upper i = false → upper j = true → upperBound i + guard ≤ lower j) :
    ∀ i j, i ≠ j → (E i).SeparatedBy (E j) guard ∨
      upperBound i + guard ≤ lower j ∨ upperBound j + guard ≤ lower i := by
  intro i j hij
  by_cases hFlags : ∀ k, ((C i).lower k = A.lower k ↔ (C j).lower k = A.lower k)
  · have hDifferent : upper i ≠ upper j := by
      intro he
      have hNo := hSameCap i j hij he
      let x : Site 2 := fun k => if (C i).lower k = A.lower k then A.lower k else A.upper k - 1
      have hIn (k : Fin 2) :
          ((C i).lower k ≤ x k ∧ x k < (C i).upper k) ∧
          ((C j).lower k ≤ x k ∧ x k < (C j).upper k) := by
        have hi := hPositive i k
        have hj := hPositive j k
        by_cases hc : (C i).lower k = A.lower k
        · have hd := (hFlags k).mp hc
          simp only [x, if_pos hc]
          exact ⟨⟨hc.le, hc ▸ hi⟩, hd.le, hd ▸ hj⟩
        · have hd : (C j).lower k ≠ A.lower k := fun h => hc ((hFlags k).mpr h)
          have hiU := (hCorner i k).resolve_left hc
          have hjU := (hCorner j k).resolve_left hd
          simp only [x, if_neg hc]
          exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
      exact Finset.disjoint_left.mp hNo ((C i).mem_finsetCells_iff x |>.mpr fun k => (hIn k).1)
        ((C j).mem_finsetCells_iff x |>.mpr fun k => (hIn k).2)
    cases hi : upper i <;> cases hj : upper j
    · exact (hDifferent (hi.trans hj.symm)).elim
    · exact Or.inr (Or.inl (hEndBands i j hi hj))
    · exact Or.inr (Or.inr (hEndBands j i hj hi))
    · exact (hDifferent (hi.trans hj.symm)).elim
  · obtain ⟨k, hk⟩ := not_forall.mp hFlags
    have hi := hNear i k
    have hj := hNear j k
    have hw := hWide k
    apply Or.inl
    refine ⟨k, ?_⟩
    by_cases hc : (C i).lower k = A.lower k
    · have hd : (C j).lower k ≠ A.lower k := fun h => hk ⟨fun _ => h, fun _ => hc⟩
      rw [if_pos hc] at hi
      rw [if_neg hd] at hj
      exact Or.inl (by omega)
    · have hd : (C j).lower k = A.lower k := by
        by_contra hd
        exact hk ⟨fun h => (hc h).elim, fun h => (hd h).elim⟩
      rw [if_neg hc] at hi
      rw [if_pos hd] at hj
      exact Or.inr (by omega)

end ContinuousRectangleTilings
