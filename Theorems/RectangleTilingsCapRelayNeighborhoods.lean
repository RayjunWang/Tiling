import Theorems.RectangleTilingsActualCapFourCellRelay
import Theorems.RectangleTilingsCapCornerForeignColumns

/-! Every part of a cap relay stays in its own bounded corner neighborhood.
An uncovered corner gives a real transverse guard from active physical boxes. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

def NearSameCapCorner (A C D : HalfOpenLatticeBox 2) (reach : ℤ) : Prop :=
  ∀ j, if C.lower j = A.lower j then D.upper j ≤ A.lower j + reach
    else A.upper j - reach ≤ D.lower j

theorem nearSameCapCorner_separated_of_uncovered {A C D E : HalfOpenLatticeBox 2}
    (reach gap : ℤ)
    (hCorner : ∀ j, C.lower j = A.lower j ∨ C.upper j = A.upper j)
    (hC : ∀ j, C.lower j < C.upper j) (hE : ∀ j, E.lower j < E.upper j)
    (hD : NearSameCapCorner A C D reach)
    (hGuard : ∀ j, (E.lower j = A.lower j ∨ A.lower j + reach + gap ≤ E.lower j) ∧
      (E.upper j = A.upper j ∨ E.upper j + gap + reach ≤ A.upper j))
    (hNo : Disjoint C.finsetCells E.finsetCells) : D.SeparatedBy E gap := by
  by_contra hn
  let x : Site 2 := fun j => if C.lower j = A.lower j then A.lower j else A.upper j - 1
  have hX (j : Fin 2) :
      (C.lower j ≤ x j ∧ x j < C.upper j) ∧ E.lower j ≤ x j ∧ x j < E.upper j := by
    have hc := hC j
    have he := hE j
    have hd := hD j
    by_cases hSide : C.lower j = A.lower j
    · rw [if_pos hSide] at hd
      have hEdge : E.lower j = A.lower j := (hGuard j).1.resolve_right
        (fun hg => hn ⟨j, Or.inl (by omega)⟩)
      simp only [x, if_pos hSide]
      exact ⟨⟨hSide.le, hSide ▸ hc⟩, hEdge.le, hEdge ▸ he⟩
    · have hUp := (hCorner j).resolve_left hSide
      rw [if_neg hSide] at hd
      have hEdge : E.upper j = A.upper j := (hGuard j).2.resolve_right
        (fun hg => hn ⟨j, Or.inr (by omega)⟩)
      simp only [x, if_neg hSide]
      exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  exact Finset.disjoint_left.mp hNo ((C.mem_finsetCells_iff x).mpr fun j => (hX j).1)
    ((E.mem_finsetCells_iff x).mpr fun j => (hX j).2)

theorem distinctNearCapCorners_separated
    {A C T D E : HalfOpenLatticeBox 2} (reach gap : ℤ)
    (hC : ∀ j, (C.lower j = A.lower j ∨ C.upper j = A.upper j) ∧ C.lower j < C.upper j)
    (hT : ∀ j, (T.lower j = A.lower j ∨ T.upper j = A.upper j) ∧ T.lower j < T.upper j)
    (hD : NearSameCapCorner A C D reach) (hE : NearSameCapCorner A T E reach)
    (hWide : ∀ j, 2 * reach + gap ≤ A.upper j - A.lower j)
    (hApart : Disjoint C.finsetCells T.finsetCells) : D.SeparatedBy E gap := by
  have hDiff : ∃ j, ¬ ((C.lower j = A.lower j) ↔ (T.lower j = A.lower j)) := by
    by_contra hn
    push Not at hn
    let x : Site 2 := fun j => if C.lower j = A.lower j then A.lower j else A.upper j - 1
    have hMem (j : Fin 2) :
        (C.lower j ≤ x j ∧ x j < C.upper j) ∧ T.lower j ≤ x j ∧ x j < T.upper j := by
      have hc := hC j
      have ht := hT j
      by_cases hcL : C.lower j = A.lower j
      · have htL := (hn j).mp hcL
        simp only [x, if_pos hcL]
        exact ⟨⟨hcL.le, hcL ▸ hc.2⟩, htL.le, htL ▸ ht.2⟩
      · have htL : T.lower j ≠ A.lower j := fun he => hcL ((hn j).mpr he)
        have hcU := hc.1.resolve_left hcL
        have htU := ht.1.resolve_left htL
        have hcP := hc.2
        have htP := ht.2
        simp only [x, if_neg hcL]
        exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    exact Finset.disjoint_left.mp hApart ((C.mem_finsetCells_iff x).mpr fun j => (hMem j).1)
      ((T.mem_finsetCells_iff x).mpr fun j => (hMem j).2)
  obtain ⟨j, hj⟩ := hDiff
  have hd := hD j
  have he := hE j
  have hSpace := hWide j
  refine ⟨j, ?_⟩
  by_cases hc : C.lower j = A.lower j
  · have ht : T.lower j ≠ A.lower j := fun ht => hj ⟨fun _ => ht, fun _ => hc⟩
    rw [if_pos hc] at hd
    rw [if_neg ht] at he
    exact Or.inl (by omega)
  · have ht : T.lower j = A.lower j := by
      by_contra ht
      exact hj ⟨fun h => (hc h).elim, fun h => (ht h).elim⟩
    rw [if_neg hc] at hd
    rw [if_pos ht] at he
    exact Or.inr (by omega)

theorem HalfOpenLatticeBox.separatedBy_of_lateral {D E : HalfOpenLatticeBox 3} {gap : ℤ}
    (h : (tailLatticeBox D).SeparatedBy (tailLatticeBox E) gap) : D.SeparatedBy E gap := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j.succ, hj⟩

end ContinuousRectangleTilings
