import Theorems.RectangleTilingsControlledRegularEnclosures
import Theorems.RectangleTilingsRegularCutPhase
import Theorems.RectangleTilingsForeignEnclosureGeometry

/-! A literal source interval acquires coarse regular endpoints while retaining its original period. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_phaseRegularIntervalEnclosure (lo hi a b : ℤ) (C M : ℕ) (hC : 0 < C)
    (hInside : lo ≤ a ∧ a ≤ b ∧ b ≤ hi) (hWidth : (C : ℤ) ≤ b - a)
    (hLower : a = lo ∨ (C : ℤ) ≤ a - lo)
    (hUpper : b = hi ∨ (C : ℤ) ≤ hi - b)
    (hPeriod : M ∣ C) (hPhase : hi ≡ lo [ZMOD (M : ℤ)]) :
    ∃ l r : ℕ, l ≤ (hi - lo).toNat / C ∧ r ≤ (hi - lo).toNat / C ∧
      let left := regularIntervalCut lo (hi - lo).toNat C l
      let right := regularIntervalCut lo (hi - lo).toNat C r
      lo ≤ left ∧ left ≤ a ∧ b ≤ right ∧ right ≤ hi ∧ (C : ℤ) ≤ right - left ∧
      a - left ≤ 3 * (C : ℤ) ∧ right - b ≤ 3 * (C : ℤ) ∧
      left ≡ lo [ZMOD (M : ℤ)] ∧ right ≡ lo [ZMOD (M : ℤ)] ∧
      (4 * (C : ℤ) ≤ a - lo → lo < left) ∧
      (4 * (C : ℤ) ≤ hi - b → right < hi) := by
  classical
  let ambient : HalfOpenLatticeBox 1 := ⟨fun _ => lo, fun _ => hi⟩
  let source : Unit → HalfOpenLatticeBox 1 := fun _ => ⟨fun _ => a, fun _ => b⟩
  have hAmbient : ∀ j, (C : ℤ) ≤ ambient.upper j - ambient.lower j := fun _ => by dsimp [ambient]; omega
  obtain ⟨lower, upper, hLowerIndex, hUpperIndex, hContains, hLowerPad, hUpperPad, _, _⟩ :=
    exists_boundaryControlledRegularEnclosures hC ambient (Finset.univ : Finset Unit) source hAmbient
      (fun _ _ _ => hInside) (fun _ _ _ => hLower) (fun _ _ _ => hUpper)
  let enclosure := regularBoxEnclosure ambient C (lower ()) (upper ())
  have hn : enclosure.lower 0 ≤ a ∧ a ≤ b ∧ b ≤ enclosure.upper 0 := hContains () (Finset.mem_univ _) 0
  have hl : a - enclosure.lower 0 ≤ 3 * (C : ℤ) := (hLowerPad () (Finset.mem_univ _) 0).2
  have hu : enclosure.upper 0 - b ≤ 3 * (C : ℤ) := (hUpperPad () (Finset.mem_univ _) 0).2
  have hOrder : ∀ j, enclosure.lower j ≤ enclosure.upper j := by
    intro j
    have hh := hContains () (Finset.mem_univ _) j
    exact hh.1.trans (hh.2.1.trans hh.2.2)
  have hNested := regularBoxEnclosure_nested_of_ordered hC ambient (lower ()) (upper ()) hAmbient
    (hLowerIndex ()) (hUpperIndex ()) hOrder
  have hBounds := hNested 0
  have hp := regularBoxEnclosure_modEq_axis ambient 0 M C (lower ()) (upper ())
    (by dsimp [ambient]; omega) hPeriod hPhase
  refine ⟨lower () 0, upper () 0, hLowerIndex () 0, hUpperIndex () 0, ?_⟩
  change lo ≤ enclosure.lower 0 ∧ enclosure.lower 0 ≤ a ∧ b ≤ enclosure.upper 0 ∧ enclosure.upper 0 ≤ hi ∧
    (C : ℤ) ≤ enclosure.upper 0 - enclosure.lower 0 ∧ a - enclosure.lower 0 ≤ 3 * (C : ℤ) ∧
    enclosure.upper 0 - b ≤ 3 * (C : ℤ) ∧ enclosure.lower 0 ≡ lo [ZMOD (M : ℤ)] ∧
    enclosure.upper 0 ≡ lo [ZMOD (M : ℤ)] ∧ (4 * (C : ℤ) ≤ a - lo → lo < enclosure.lower 0) ∧
    (4 * (C : ℤ) ≤ hi - b → enclosure.upper 0 < hi)
  have hPos : (0 : ℤ) < C := Int.natCast_pos.mpr hC
  exact ⟨hBounds.1, hn.1, hn.2.2, hBounds.2.2, by omega, hl, hu, hp.1, hp.2, by omega, by omega⟩

end ContinuousRectangleTilings
