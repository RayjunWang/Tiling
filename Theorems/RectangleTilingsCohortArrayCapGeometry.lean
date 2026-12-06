import Theorems.RectangleTilingsCohortUpperChart

/-! The selected output arrays are literal bounded macro holes of the cap room. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings
namespace ProtectedCohortExterior

open ProjectedArray

section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] {g : ℤ}
  {L : ProtectedNetworkLayout V E g} {branch : I → CohortTerminalBranch L}
  (X : ProtectedCohortExterior L branch)
  (chart : ∀ t, CohortInputBoxChart g (branch t).input (branch t).window)

def capSlot (v : V) : X.UpperSlot chart := ⟨none, L.roomCoreSlot v⟩

variable {P : Finset (Box 4)} {M : ℕ+} {i : Fin 4} {a clearance front bound : ℕ}
  (cap : V) (A : PhysicalCohortArrayPattern P M i X.physicalInput (L.roomCore cap) a clearance front bound)

def capArrayIndices (t : X.UpperSlot chart) : Finset (Fin A.count) := by
  classical
  exact if t = X.capSlot chart cap then Finset.univ else ∅

def capArrayHoles (t : X.UpperSlot chart) : Finset (Site 3) :=
  (X.capArrayIndices chart cap A t).biUnion fun q => (arrayFootprint i (A.array q) a).finsetCells

theorem capArrayHoles_at_cap : X.capArrayHoles chart cap A (X.capSlot chart cap) = A.region := by
  classical
  simp [capArrayHoles, capArrayIndices, PhysicalCohortArrayPattern.region]

theorem capArrayHoles_off_cap {t : X.UpperSlot chart} (ht : t ≠ X.capSlot chart cap) :
    X.capArrayHoles chart cap A t = ∅ := by
  classical
  simp [capArrayHoles, capArrayIndices, ht]

theorem capArrayIndices_count (t : X.UpperSlot chart) :
    (X.capArrayIndices chart cap A t).card ≤ bound := by
  classical
  by_cases h : t = X.capSlot chart cap
  · simp only [capArrayIndices, if_pos h, Finset.card_univ, Fintype.card_fin]
    exact A.count_le
  · simp [capArrayIndices, h]

theorem capArrayIndex_owner {t : X.UpperSlot chart} {q : Fin A.count}
    (hq : q ∈ X.capArrayIndices chart cap A t) : t = X.capSlot chart cap := by
  classical
  by_contra ht
  simp [capArrayIndices, ht] at hq

theorem capArray_geometry {t : X.UpperSlot chart} {q : Fin A.count}
    (hq : q ∈ X.capArrayIndices chart cap A t) :
    (arrayFootprint i (A.array q) a).IsNestedIn (X.upperBox chart t) ∧
    ∀ j, (X.upperBox chart t).lower j + (clearance : ℤ) ≤ (arrayFootprint i (A.array q) a).lower j ∧
      (arrayFootprint i (A.array q) a).upper j + (clearance : ℤ) ≤ (X.upperBox chart t).upper j := by
  obtain rfl := X.capArrayIndex_owner chart cap A hq
  have h := A.clearance q
  refine ⟨?_, h⟩
  change (arrayFootprint i (A.array q) a).IsNestedIn (L.roomCore cap)
  intro j
  have hh := h j
  have hOrder := arrayFootprint_ordered i (A.array q) a j
  have hg : (0 : ℤ) ≤ clearance := Int.natCast_nonneg _
  exact ⟨by omega, hOrder, by omega⟩

theorem capArray_macroWidths 
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (q : Fin A.count) (j : Fin 3) :
    ∃ n : ℕ+, (n : ℕ) ≤ (M : ℕ) ∧
      (arrayFootprint i (A.array q) a).upper j - (arrayFootprint i (A.array q) a).lower j = ((a * (n : ℕ) : ℕ) : ℤ) :=
  ⟨deleteAxisBox i (A.array q).tile.val j,
    Nat.le_of_dvd M.pos (hM _ (A.array q).tile.property (i.succAbove j)),
    arrayFootprint_width i (A.array q) a j⟩

theorem upper_punctured_cover_eq (hg : 0 < g) :
    (Finset.univ.biUnion fun t => (X.upperBox chart t).finsetCells \ X.capArrayHoles chart cap A t) =
      X.inner \ A.region := by
  have hSite : A.region ⊆ (X.upperBox chart (X.capSlot chart cap)).finsetCells := A.region_subset_room
  have hd := X.upperBox_pairwiseDisjoint chart hg
  rw [← X.upper_union_eq chart]
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
  constructor
  · rintro ⟨t, ht, hr⟩
    refine ⟨⟨t, ht⟩, ?_⟩
    intro ha
    by_cases he : t = X.capSlot chart cap
    · subst t
      exact hr ((X.capArrayHoles_at_cap chart cap A).symm ▸ ha)
    · exact Finset.disjoint_left.mp (hd he) ht (hSite ha)
  · rintro ⟨⟨t, ht⟩, hn⟩
    refine ⟨t, ht, ?_⟩
    by_cases he : t = X.capSlot chart cap
    · subst t
      rwa [X.capArrayHoles_at_cap chart cap A]
    · simp [X.capArrayHoles_off_cap chart cap A he]

theorem capArrayHoles_avoid_faceFrame {D : ℕ} (hD : D ≤ clearance)
    {u v : X.UpperSlot chart} (W : OrientedFatFaceFrame (X.upperBox chart) D u v) :
    Disjoint W.frame.box.finsetCells (X.capArrayHoles chart cap A u ∪ X.capArrayHoles chart cap A v) := by
  apply Finset.disjoint_left.mpr
  intro x hx hHole
  let p := W.frame
  have hl : (X.upperBox chart p.lowerCell).upper p.axis = p.level := p.lowerFace
  have hu : (X.upperBox chart p.upperCell).lower p.axis = p.level := p.upperFace
  have hBox := (p.box.mem_finsetCells_iff x).mp hx p.axis
  have hD' : (D : ℤ) ≤ clearance := by exact_mod_cast hD
  have hNo (t : X.UpperSlot chart) (ht : t = p.lowerCell ∨ t = p.upperCell)
      (hx' : x ∈ X.capArrayHoles chart cap A t) : False := by
    obtain ⟨q, hq, hqx⟩ := Finset.mem_biUnion.mp hx'
    have hG := (X.capArray_geometry chart cap A hq).2 p.axis
    have hA := ((arrayFootprint i (A.array q) a).mem_finsetCells_iff x).mp hqx p.axis
    rcases ht with rfl | rfl
    · have hB := p.boxLower
      omega
    · have hB := p.boxUpper
      omega
  rcases W.incident with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rcases Finset.mem_union.mp hHole with h | h
    · exact hNo u (Or.inl h₁.symm) h
    · exact hNo v (Or.inr h₂.symm) h
  · rcases Finset.mem_union.mp hHole with h | h
    · exact hNo u (Or.inr h₂.symm) h
    · exact hNo v (Or.inl h₁.symm) h

end

end ProtectedCohortExterior
end ContinuousRectangleTilings

