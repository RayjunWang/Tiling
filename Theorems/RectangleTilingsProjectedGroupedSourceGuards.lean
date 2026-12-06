import Theorems.RectangleTilingsPhaseProjectedBoxGeometry

/-! Original protected source guards survive on an actual common active
normal slice. A guard cannot be witnessed solely in the deleted axis
when both literal source intervals contain the same slice coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

def dropLatticeBoxCoordinate {n : ℕ} (B : HalfOpenLatticeBox (n + 1))
    (normal : Fin (n + 1)) : HalfOpenLatticeBox n :=
  ⟨normal.removeNth B.lower, normal.removeNth B.upper⟩

theorem dropLatticeBoxCoordinate_four (B : HalfOpenLatticeBox 4) (normal : Fin 4) :
    dropLatticeBoxCoordinate B normal = projectedLatticeBox B normal := rfl

theorem dropLatticeBoxCoordinate_zero {n : ℕ} (B : HalfOpenLatticeBox (n + 1)) :
    dropLatticeBoxCoordinate B 0 = tailLatticeBox B := by
  apply HalfOpenLatticeBox.ext <;> funext j <;> rfl

theorem HalfOpenLatticeBox.SeparatedBy.projected_of_common_coordinate
    {n : ℕ} {A B : HalfOpenLatticeBox (n + 1)} {normal : Fin (n + 1)} {gap : ℤ}
    (h : A.SeparatedBy B gap) (hGap : 0 ≤ gap) (z : ℤ)
    (hA : A.lower normal ≤ z ∧ z < A.upper normal)
    (hB : B.lower normal ≤ z ∧ z < B.upper normal) :
    (dropLatticeBoxCoordinate A normal).SeparatedBy (dropLatticeBoxCoordinate B normal) gap := by
  obtain ⟨k, hk⟩ := h
  have hNe : k ≠ normal := by
    intro hkn
    subst k
    rcases hk with hk | hk <;> omega
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hNe
  exact ⟨j, hk⟩

def activeNormalSources {n : ℕ} {ι : Type} (I : Finset ι)
    (source : ι → HalfOpenLatticeBox (n + 1)) (normal : Fin (n + 1)) (z : ℤ) : Finset ι :=
  I.filter fun r => (source r).lower normal ≤ z ∧ z < (source r).upper normal

theorem activeNormalSources_projected_guards {n : ℕ} {ι : Type}
    (I : Finset ι) (source : ι → HalfOpenLatticeBox (n + 1)) (normal : Fin (n + 1)) (z gap : ℤ)
    (hGap : 0 ≤ gap)
    (hGuard : (I : Set ι).Pairwise fun r s => (source r).SeparatedBy (source s) gap) :
    ((activeNormalSources I source normal z : Finset ι) : Set ι).Pairwise fun r s =>
      (dropLatticeBoxCoordinate (source r) normal).SeparatedBy (dropLatticeBoxCoordinate (source s) normal) gap := by
  intro r hr s hs hrs
  obtain ⟨hrI, hrZ⟩ := Finset.mem_filter.mp hr
  obtain ⟨hsI, hsZ⟩ := Finset.mem_filter.mp hs
  exact (hGuard hrI hsI hrs).projected_of_common_coordinate hGap z hrZ hsZ

theorem activeNormalSources_projected_foreign_guard {n : ℕ} {ι κ : Type}
    (I : Finset ι) (J : Finset κ) (source : ι → HalfOpenLatticeBox (n + 1))
    (foreign : κ → HalfOpenLatticeBox (n + 1)) (normal : Fin (n + 1)) (z gap : ℤ)
    (hGap : 0 ≤ gap)
    (hGuard : ∀ r ∈ I, ∀ s ∈ J, (source r).SeparatedBy (foreign s) gap) :
    ∀ r ∈ activeNormalSources I source normal z,
    ∀ s ∈ activeNormalSources J foreign normal z,
      (dropLatticeBoxCoordinate (source r) normal).SeparatedBy (dropLatticeBoxCoordinate (foreign s) normal) gap := by
  intro r hr s hs
  obtain ⟨hrI, hrZ⟩ := Finset.mem_filter.mp hr
  obtain ⟨hsJ, hsZ⟩ := Finset.mem_filter.mp hs
  exact (hGuard r hrI s hsJ).projected_of_common_coordinate hGap z hrZ hsZ

theorem activeNormalSources_card_le {n : ℕ} {ι : Type} (I : Finset ι)
    (source : ι → HalfOpenLatticeBox (n + 1)) (normal : Fin (n + 1)) (z : ℤ) :
    (activeNormalSources I source normal z).card ≤ I.card := Finset.card_filter_le _ _

theorem projected_sourceFrame_geometry {n : ℕ} (A F : HalfOpenLatticeBox (n + 1))
    (normal : Fin (n + 1)) (bound : ℤ) (hNest : F.IsNestedIn A)
    (hWidth : ∀ j ≠ normal, F.upper j - F.lower j ≤ bound) :
    (dropLatticeBoxCoordinate F normal).IsNestedIn (dropLatticeBoxCoordinate A normal) ∧
      ∀ j, (dropLatticeBoxCoordinate F normal).upper j - (dropLatticeBoxCoordinate F normal).lower j ≤ bound := by
  exact ⟨fun j => hNest (normal.succAbove j), fun j => hWidth (normal.succAbove j) (Fin.succAbove_ne normal j)⟩

end ContinuousRectangleTilings

