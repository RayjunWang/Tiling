import Theorems.RectangleTilingsStartingNativeOwnerNode
import Theorems.RectangleTilingsWideEventAtlasFatness

/-! Read the literal original footprint and periodic carrier from each actual native enclosure. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

namespace ContinuousRectangleTilings

open LiteralCohortTags

theorem existsUnique_startingCollarSlot_of_owner {ι : Type}
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (v : ↥S) (hMode : eventMode S level len start top v.val = .startingParked) :
    ∃! t : ↥(startingCollarSlots S level len start top), eventOwner S level len start top t.val = v := by
  have hExit : (eventMode S level len start top v.val).hasExit 1 := by
    simp [hMode, OpenCornerExteriorMode.hasExit]
  obtain ⟨hOn, _, _⟩ := nativeNodeSlots_modes S level len start top v
  obtain ⟨t, ht⟩ := (hOn 1).mp hExit
  have hOwn : eventOwner S level len start top t.val = v :=
    (mem_nativeNodeSlots S level len start top).mp t.property
  have hStart : t.val.val.2 = false := by
    cases he : t.val.val.2
    · rfl
    · simp [LiteralCohortTags.axis, he] at ht
  have hVal : t.val.val.1 = v.val := congrArg Subtype.val hOwn
  let i : ↥(startingCollarSlots S level len start top) := ⟨t.val, (mem_startingCollarSlots S level len start top).mpr
    ⟨hStart, hVal ▸ hMode⟩⟩
  refine ⟨i, hOwn, ?_⟩
  intro j hj
  apply Subtype.ext
  exact eventOwner_axis_injective S level len start top j.val i.val (hj.trans hOwn.symm)
    ((startingSlot_axis S level len start top j).trans (startingSlot_axis S level len start top i).symm)

/-- All of the physical carrier fits the actual inner native node.
The two grown base coordinates use the literal selected M-lengths. -/
theorem openCornerCarrier_nested_nativeNode
    (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (lo hi : Site 3)
    (hFL : ∀ j, f j ≤ L j) (hLo : ∀ j, lo j ≤ 0)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) ≤ hi j) :
    (openCornerArenas a s f L).carrier.IsNestedIn (openCornerBox a s lo hi) := by
  intro j
  have h₁ := hLo j
  have h₂ := hHi j
  have h₃ := hFL j
  fin_cases j
  · cases hs : s 0 <;>
      simp [openCornerArenas, openCornerRect, openCornerBox, openCornerReach, hs] at h₁ h₂ h₃ ⊢ <;> omega
  · cases hs : s 1 <;>
      simp [openCornerArenas, openCornerRect, openCornerBox, openCornerReach, hs] at h₁ h₂ h₃ ⊢ <;> omega
  · cases hs : s 2 <;>
      simp [openCornerArenas, openCornerRect, openCornerBox, openCornerReach, hs] at h₁ h₂ h₃ ⊢ <;> omega

theorem openCornerCarrier_charge_zero_for_periodic_lengths
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) (M : ℕ+)
    (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (hPeriod : (M : ℕ) ∣ L 1) :
    finiteRegionCharge Q (openCornerArenas a s f L).carrier.finsetCells = 0 := by
  apply hQ.latticeBoxCharge_zero_of_one_multiple_side_three M hM _ _ 1
  · change (M : ℤ) ∣ (openCornerBox a s ![0, 0, 0] ![(f 0 : ℤ), (L 1 : ℤ), (L 2 : ℤ)]).upper 1 -
      (openCornerBox a s ![0, 0, 0] ![(f 0 : ℤ), (L 1 : ℤ), (L 2 : ℤ)]).lower 1
    rw [openCornerBox_width]
    simpa using Int.natCast_dvd_natCast.mpr hPeriod
  · intro j
    apply sub_nonneg.mp
    change (0 : ℤ) ≤ (openCornerBox a s ![0, 0, 0] ![(f 0 : ℤ), (L 1 : ℤ), (L 2 : ℤ)]).upper j -
      (openCornerBox a s ![0, 0, 0] ![(f 0 : ℤ), (L 1 : ℤ), (L 2 : ℤ)]).lower j
    rw [openCornerBox_width]
    fin_cases j <;> simp

end ContinuousRectangleTilings
