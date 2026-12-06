import Theorems.RectangleTilingsPhaseStationaryCells
import Theorems.RectangleTilingsPhaseCapWrapperCharge
import Theorems.RectangleTilingsPrivateWrapper

/-! Enumerate the literal central wrapper. A full native producer is
clipped only for the central slices, and its entire region still
belongs to the union with the two phase caps. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

def wholeNativeSpineCell {ζ κ σ : Type} (spine : ζ → HalfOpenLatticeBox 3)
    (native : κ → HalfOpenLatticeBox 3) (relay : σ → Fin 4 → HalfOpenLatticeBox 3)
    (lo hi : ℤ) : (ζ ⊕ (κ ⊕ (σ × Fin 4))) → HalfOpenLatticeBox 3 :=
  Sum.elim spine (Sum.elim (fun i => phaseNormalClip (native i) 0 lo hi) (fun i => relay i.1 i.2))

theorem wholeNativeSpineCatalogue_readback {ζ κ σ : Type} [Fintype ζ] [Fintype κ] [Fintype σ]
    (A : HalfOpenLatticeBox 3) (lo hi : ℤ) (hLo : A.lower 0 ≤ lo) (hSpan : lo ≤ hi) (hHi : hi ≤ A.upper 0)
    (spine : ζ → HalfOpenLatticeBox 3) (native : κ → HalfOpenLatticeBox 3)
    (relay : σ → Fin 4 → HalfOpenLatticeBox 3) (M : ℕ)
    (hCore : ∀ i, (spine i).IsNestedIn (A.axisSlab 0 lo hi) ∧
      (spine i).lower 0 ≡ lo [ZMOD (M : ℤ)] ∧ (spine i).upper 0 ≡ lo [ZMOD (M : ℤ)])
    (hNative : ∀ i, (native i).IsNestedIn A ∧
      max lo ((native i).lower 0) ≤ min hi ((native i).upper 0) ∧
      max lo ((native i).lower 0) ≡ lo [ZMOD (M : ℤ)] ∧ min hi ((native i).upper 0) ≡ lo [ZMOD (M : ℤ)])
    (hRelay : ∀ i v, (relay i v).IsNestedIn (A.axisSlab 0 lo hi) ∧
      (relay i v).lower 0 ≡ lo [ZMOD (M : ℤ)] ∧ (relay i v).upper 0 ≡ lo [ZMOD (M : ℤ)]) :
    let W := wholeNativeSpineCell spine native relay lo hi
    let arena := Finset.univ.biUnion (fun i => (spine i).finsetCells)
    let full := Finset.univ.biUnion (fun i => (native i).finsetCells)
    let tails := Finset.univ.biUnion (fun i => Finset.univ.biUnion fun v => (relay i v).finsetCells)
    let middle := Finset.univ.biUnion (fun i => (W i).finsetCells)
    let caps := phaseCapCells A 0 lo hi
    (∀ i, (W i).IsNestedIn (A.axisSlab 0 lo hi) ∧
      (W i).lower 0 ≡ lo [ZMOD (M : ℤ)] ∧ (W i).upper 0 ≡ lo [ZMOD (M : ℤ)]) ∧
    middle = arena ∪ (full.filter (fun z => lo ≤ z 0 ∧ z 0 < hi) ∪ tails) ∧
    caps ∪ middle = caps ∪ (arena ∪ (full ∪ tails)) := by
  intro W arena full tails middle caps
  have hShape (i : κ) : (phaseNormalClip (native i) 0 lo hi).IsNestedIn (A.axisSlab 0 lo hi) := by
    intro j
    by_cases hj : j = 0
    · subst j
      simpa only [phaseNormalClip, HalfOpenLatticeBox.axisSlab, Function.update_self] using
        And.intro (le_max_left lo ((native i).lower 0)) (And.intro (hNative i).2.1 (min_le_left hi ((native i).upper 0)))
    · simpa only [phaseNormalClip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using (hNative i).1 j
  have hW (i : ζ ⊕ (κ ⊕ (σ × Fin 4))) : (W i).IsNestedIn (A.axisSlab 0 lo hi) ∧
      (W i).lower 0 ≡ lo [ZMOD (M : ℤ)] ∧ (W i).upper 0 ≡ lo [ZMOD (M : ℤ)] := by
    rcases i with i | (i | ⟨i, v⟩)
    · exact hCore i
    · exact ⟨hShape i, (hNative i).2.2⟩
    · exact hRelay i v
  have hMid : middle = arena ∪ (full.filter (fun z => lo ≤ z 0 ∧ z 0 < hi) ∪ tails) := by
    ext z
    simp only [middle, arena, full, tails, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_filter]
    constructor
    · rintro ⟨i | (i | ⟨i, v⟩), hz⟩
      · exact Or.inl ⟨i, hz⟩
      · obtain ⟨hF, hLo, hHi⟩ := (mem_phaseNormalClip _ _ _ _ _).mp hz
        exact Or.inr (Or.inl ⟨⟨i, hF⟩, hLo, hHi⟩)
      · exact Or.inr (Or.inr ⟨i, v, hz⟩)
    · rintro (⟨i, hz⟩ | ⟨⟨i, hz⟩, ha, hb⟩ | ⟨i, v, hz⟩)
      · exact ⟨.inl i, hz⟩
      · exact ⟨.inr (.inl i), (mem_phaseNormalClip _ _ _ _ _).mpr ⟨hz, ha, hb⟩⟩
      · exact ⟨.inr (.inr (i, v)), hz⟩
  refine ⟨hW, hMid, ?_⟩
  rw [hMid]
  obtain ⟨_, hCap⟩ := phaseCaps_partition A 0 lo hi hLo hSpan hHi
  ext z
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (hc | ha | ⟨hf, _⟩ | ht)
    · exact Or.inl hc
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr (Or.inl hf))
    · exact Or.inr (Or.inr (Or.inr ht))
  · rintro (hc | ha | hf | ht)
    · exact Or.inl hc
    · exact Or.inr (Or.inl ha)
    · obtain ⟨i, _, hz⟩ := Finset.mem_biUnion.mp hf
      have hzA := (hNative i).1.finsetCells_subset hz
      rw [← hCap] at hzA
      rcases Finset.mem_union.mp hzA with hC | hS
      · exact Or.inl hC
      · obtain ⟨ha, hb, _⟩ := (A.mem_axisSlab_finsetCells 0 lo hi z).mp hS
        exact Or.inr (Or.inr (Or.inl ⟨hf, ha, hb⟩))
    · exact Or.inr (Or.inr (Or.inr ht))

end ContinuousRectangleTilings

