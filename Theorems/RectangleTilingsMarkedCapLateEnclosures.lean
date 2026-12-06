import Theorems.RectangleTilingsNativeCapLateEnclosures

/-! Foreign cap obstacles share the late endpoint grid, while only marked
native enclosures need a free fixed-aperture corner. Foreign rods may
span other coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_markedNativeCapLateEnclosures {d : ℕ} {ι : Type}
    (mesh coarse side guard : ℕ) (hMesh : 0 < mesh) (hCoarse : 0 < coarse)
    (hDiv : mesh ∣ coarse) (hSide : 2 * (side + guard) ≤ coarse)
    (B : HalfOpenLatticeBox d) (I active : Finset ι) (H : ι → HalfOpenLatticeBox d) (hActive : active ⊆ I)
    (clear : ℤ)
    (hB : ∀ j, (coarse : ℤ) ≤ B.upper j - B.lower j)
    (hH : ∀ i ∈ I, (H i).IsNestedIn B)
    (hNonspan : ∀ i ∈ active, ∀ j, (H i).upper j - (H i).lower j < B.upper j - B.lower j)
    (hLower : ∀ i ∈ I, ∀ j, (H i).lower j = B.lower j ∨ (coarse : ℤ) ≤ (H i).lower j - B.lower j)
    (hUpper : ∀ i ∈ I, ∀ j, (H i).upper j = B.upper j ∨ (coarse : ℤ) ≤ B.upper j - (H i).upper j)
    (hPair : (I : Set ι).Pairwise fun i k => (H i).SeparatedBy (H k) (6 * (coarse : ℤ) + clear)) :
    ∃ (E : ι → HalfOpenLatticeBox d) (levels : Fin d → Finset ℤ),
      (∀ i ∈ I, (H i).IsNestedIn (E i) ∧ (E i).IsNestedIn B) ∧
      (∀ i ∈ I, HasRegularEndpoints B mesh (E i) ∧ HasRegularEndpoints B coarse (E i)) ∧
      (∀ i ∈ active, ∀ j, (H i).upper j - (H i).lower j + 2 * ((side + guard : ℕ) : ℤ) ≤ (E i).upper j - (E i).lower j) ∧
      (∀ j, (levels j).card ≤ 2 * I.card + 2 ∧ B.lower j ∈ levels j ∧ B.upper j ∈ levels j) ∧
      (∀ i ∈ I, ∀ j, (E i).lower j ∈ levels j ∧ (E i).upper j ∈ levels j) ∧
      (∀ j x z, x ∈ levels j → z ∈ levels j → x < z → (coarse : ℤ) ≤ z - x) ∧
      (∀ i ∈ I, ∀ j, (E i).upper j - (H i).upper j ≤ 3 * (coarse : ℤ) ∧
        (H i).lower j - (E i).lower j ≤ 3 * (coarse : ℤ)) ∧
      ((I : Set ι).Pairwise fun i k => (E i).SeparatedBy (E k) clear) ∧
      (∀ i ∈ I, ∀ (W : HalfOpenLatticeBox d) (gap : ℤ),
        (H i).SeparatedBy W (3 * (coarse : ℤ) + gap) → (E i).SeparatedBy W gap) ∧
      ∃ corner : ι → Fin d → Bool, ∀ i ∈ active, ∀ j,
        if corner i j then (E i).lower j + ((side + guard : ℕ) : ℤ) ≤ (H i).lower j
        else (H i).upper j + ((side + guard : ℕ) : ℤ) ≤ (E i).upper j := by
  classical
  obtain ⟨lo, hi, hlo, hhi, hNest, hL, hU, hLowerInner, hUpperInner⟩ :=
    exists_boundaryControlledRegularEnclosures hCoarse B I H hB hH hLower hUpper
  let E := fun i => regularBoxEnclosure B coarse (lo i) (hi i)
  have hInside (i : ι) (hiI : i ∈ I) : (E i).IsNestedIn B := by
    apply regularBoxEnclosure_nested_of_ordered hCoarse B (lo i) (hi i) hB (hlo i) (hhi i)
    intro j
    have hn := hNest i hiI j
    exact hn.1.trans (hn.2.1.trans hn.2.2)
  have hRegular (i : ι) : HasRegularEndpoints B coarse (E i) :=
    regularBoxEnclosure_hasRegularEndpoints B coarse (lo i) (hi i) (hlo i) (hhi i)
  have hWide (i : ι) (hiI : i ∈ active) (j : Fin d) :
      (H i).upper j - (H i).lower j + 2 * ((side + guard : ℕ) : ℤ) ≤ (E i).upper j - (E i).lower j := by
    have hn := hNest i (hActive hiI) j
    change (E i).lower j ≤ (H i).lower j ∧ (H i).lower j ≤ (H i).upper j ∧
      (H i).upper j ≤ (E i).upper j at hn
    have hs : 2 * ((side + guard : ℕ) : ℤ) ≤ coarse := by exact_mod_cast hSide
    rcases hLowerInner i (hActive hiI) j with hWall | hGrow
    · have hGrow' : (coarse : ℤ) ≤ (E i).upper j - (H i).upper j := by
        apply (hUpperInner i (hActive hiI) j).resolve_left
        intro hWall'
        have hw := hNonspan i hiI j
        rw [hWall, hWall'] at hw
        omega
      change (H i).upper j - (H i).lower j + _ ≤ (E i).upper j - (E i).lower j
      change _ ≤ (E i).upper j - (H i).upper j at hGrow'
      omega
    · change (coarse : ℤ) ≤ (H i).lower j - (E i).lower j at hGrow
      omega
  obtain ⟨levels, hCount, hAmbientCuts, hECuts, hGap⟩ :=
    exists_sparseRegularEndpointCuts hCoarse B I E I.card le_rfl hB (fun i _ => hRegular i)
  have hExpansion (i : ι) (hiI : i ∈ I) (j : Fin d) :
      (E i).upper j - (H i).upper j ≤ 3 * (coarse : ℤ) ∧
        (H i).lower j - (E i).lower j ≤ 3 * (coarse : ℤ) :=
    ⟨(hU i hiI j).2, (hL i hiI j).2⟩
  have hCorners (i : ↥active) := exists_boxCorner_clearance (E i) (H i) (side + guard) (hWide i i.property)
  choose corner hCorner using hCorners
  let allCorner : ι → Fin d → Bool := fun i => if hiI : i ∈ active then corner ⟨i, hiI⟩ else fun _ => false
  refine ⟨E, levels, (fun i hiI => ⟨hNest i hiI, hInside i hiI⟩), ?_, hWide,
    (fun j => ⟨hCount j, (hAmbientCuts j).1, (hAmbientCuts j).2⟩), hECuts, hGap, hExpansion, ?_, ?_,
    allCorner, ?_⟩
  · intro i hiI
    exact ⟨(hRegular i).of_coarser_grid hMesh hCoarse hDiv, hRegular i⟩
  · intro i hiI k hkI hik
    exact controlled_enclosures_separated (H i) (H k) (E i) (E k) coarse clear
      (hExpansion i hiI) (hExpansion k hkI) (hPair hiI hkI hik)
  · intro i hiI W gap hW
    exact controlled_enclosure_avoids (H i) (E i) W coarse gap (hExpansion i hiI) hW
  · intro i hiI j
    simpa only [allCorner, dif_pos hiI] using hCorner ⟨i, hiI⟩ j

end ContinuousRectangleTilings

