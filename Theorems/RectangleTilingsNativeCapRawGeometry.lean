import Theorems.RectangleTilingsMarkedCapLateEnclosures

/-! The cap enclosure hypotheses follow from the original physical gaps
and the already bounded expansion of each unchanged native producer. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace ContinuousRectangleTilings

def nativeCapLateScale (mesh side guard outerFloor : ℕ) : ℕ :=
  mesh * (2 * (side + guard) + outerFloor + 1)

theorem nativeCapLateScale_spec (mesh side guard outerFloor : ℕ) (hMesh : 0 < mesh) :
    0 < nativeCapLateScale mesh side guard outerFloor ∧
      mesh ∣ nativeCapLateScale mesh side guard outerFloor ∧
      2 * (side + guard) ≤ nativeCapLateScale mesh side guard outerFloor ∧
      outerFloor ≤ nativeCapLateScale mesh side guard outerFloor := by
  have hf : 0 < 2 * (side + guard) + outerFloor + 1 := by omega
  have hm : 1 ≤ mesh := hMesh
  have hProduct : 2 * (side + guard) + outerFloor + 1 ≤
      mesh * (2 * (side + guard) + outerFloor + 1) := by
    exact Nat.le_mul_of_pos_left _ hMesh
  exact ⟨Nat.mul_pos hMesh hf, dvd_mul_right _ _, by dsimp [nativeCapLateScale]; omega,
    by dsimp [nativeCapLateScale]; omega⟩

theorem capHalo_geometry_of_raw_expansion {d : ℕ} {ι : Type}
    (B : HalfOpenLatticeBox d) (I active : Finset ι) (P H : ι → HalfOpenLatticeBox d)
    (hActive : active ⊆ I) (coarse bound : ℕ) (expansion clear : ℤ)
    (hHNest : ∀ i ∈ I, (H i).IsNestedIn B)
    (hPNest : ∀ i ∈ I, (P i).IsNestedIn (H i))
    (hExpansion : ∀ i ∈ I, ∀ j,
      (P i).lower j - (H i).lower j ≤ expansion ∧ (H i).upper j - (P i).upper j ≤ expansion)
    (hBound : ∀ i ∈ active, ∀ j, (P i).upper j - (P i).lower j ≤ (bound : ℤ))
    (hRoom : ∀ j, (bound : ℤ) + 2 * expansion < B.upper j - B.lower j)
    (hLower : ∀ i ∈ I, ∀ j, (P i).lower j = B.lower j ∨
      (coarse : ℤ) + expansion ≤ (P i).lower j - B.lower j)
    (hUpper : ∀ i ∈ I, ∀ j, (P i).upper j = B.upper j ∨
      (coarse : ℤ) + expansion ≤ B.upper j - (P i).upper j)
    (hPair : (I : Set ι).Pairwise fun i k => (P i).SeparatedBy (P k)
      (2 * expansion + 6 * (coarse : ℤ) + clear)) :
    (∀ i ∈ active, ∀ j, (H i).upper j - (H i).lower j < B.upper j - B.lower j) ∧
      (∀ i ∈ I, ∀ j, (H i).lower j = B.lower j ∨ (coarse : ℤ) ≤ (H i).lower j - B.lower j) ∧
      (∀ i ∈ I, ∀ j, (H i).upper j = B.upper j ∨ (coarse : ℤ) ≤ B.upper j - (H i).upper j) ∧
      ((I : Set ι).Pairwise fun i k => (H i).SeparatedBy (H k) (6 * (coarse : ℤ) + clear)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hiI j
    have he := hExpansion i (hActive hiI) j
    have hb := hBound i hiI j
    have hr := hRoom j
    omega
  · intro i hiI j
    have he := (hExpansion i hiI j).1
    rcases hLower i hiI j with hc | hg
    · have hn := (hHNest i hiI j).1
      have hp := (hPNest i hiI j).1
      exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · intro i hiI j
    have he := (hExpansion i hiI j).2
    rcases hUpper i hiI j with hc | hg
    · have hn := (hHNest i hiI j).2.2
      have hp := (hPNest i hiI j).2.2
      exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · intro i hiI k hkI hik
    obtain ⟨j, h | h⟩ := hPair hiI hkI hik
    · refine ⟨j, Or.inl ?_⟩
      have hi := (hExpansion i hiI j).2
      have hk := (hExpansion k hkI j).1
      omega
    · refine ⟨j, Or.inr ?_⟩
      have hi := (hExpansion i hiI j).1
      have hk := (hExpansion k hkI j).2
      omega

end ContinuousRectangleTilings
