import Theorems.RectangleTilingsActualTwoSidedEventAtlas

/-! The quantitative event budgets use the original physical endpoint count. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open scoped BigOperators
open PrivateCohortComb

variable {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)

/-- Each literal endpoint contributes to exactly one genuine cohort. -/
def cohortNativeEquivSlots : (Σ z : Cut S level len start top, CohortNative z) ≃
    Slot S level len start top where
  toFun := fun t => t.2.val
  invFun := fun t => ⟨slotCohortCut S level len start top t,
    ⟨t, (mem_groups S level len start top).mpr rfl⟩⟩
  left_inv := by
    rintro ⟨⟨z, hz⟩, ⟨t, ht⟩⟩
    have he : height level len t.val = z := (mem_groups S level len start top).mp ht
    subst z
    rfl
  right_inv := fun _ => rfl

theorem cohort_cut_card_le_slots :
    Fintype.card (Cut S level len start top) ≤ Fintype.card (Slot S level len start top) := by
  simp only [Cut, Slot, Fintype.card_coe, cuts]
  exact Finset.card_image_le

theorem cohortNative_card_sum :
    (∑ z : Cut S level len start top, CohortSize S level len start top z) =
      Fintype.card (Slot S level len start top) := by
  simpa only [Fintype.card_sigma, CohortNative, CohortSize, Fintype.card_coe] using
    Fintype.card_congr (cohortNativeEquivSlots S level len start top)

theorem cohort_rooms_card :
    Fintype.card (CohortRooms S level len start top) =
      3 * (Fintype.card (Slot S level len start top) + Fintype.card (Cut S level len start top)) := by
  simp only [CohortRooms, Fintype.card_sigma]
  calc
    _ = ∑ z : Cut S level len start top, 3 * (CohortSize S level len start top z + 1) := by
      apply Finset.sum_congr rfl
      intro z _
      simp [Room]
      omega
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, Nat.mul_one, cohortNative_card_sum]

theorem cohort_links_card :
    Fintype.card (CohortLinks S level len start top) =
      3 * Fintype.card (Slot S level len start top) + 2 * Fintype.card (Cut S level len start top) := by
  simp only [CohortLinks, Fintype.card_sigma]
  calc
    _ = ∑ z : Cut S level len start top, (3 * CohortSize S level len start top z + 2) := by
      apply Finset.sum_congr rfl
      intro z _
      simp [Link]
      omega
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, cohortNative_card_sum, Nat.mul_comm]

theorem cohort_room_link_budgets (maxPorts : ℕ) (hS : S.card ≤ maxPorts) :
    Fintype.card (CohortRooms S level len start top) ≤ 12 * maxPorts ∧
      Fintype.card (CohortLinks S level len start top) ≤ 10 * maxPorts ∧
      Fintype.card (Slot S level len start top) ≤ 2 * maxPorts ∧
      Fintype.card (Cut S level len start top) ≤ 2 * maxPorts := by
  have hTag : Fintype.card (Slot S level len start top) ≤ 2 * maxPorts := by
    simp only [Slot, Fintype.card_coe]
    exact (card_tags_le S level len start top).trans (Nat.mul_le_mul_left 2 hS)
  have hCut := cohort_cut_card_le_slots S level len start top
  rw [cohort_rooms_card, cohort_links_card]
  omega

theorem cohort_localPayload_count_le (z : Cut S level len start top) (maxPorts : ℕ)
    (hS : S.card ≤ maxPorts) :
    7 * Fintype.card (Room (CohortSize S level len start top z)) +
      Fintype.card (Link (CohortSize S level len start top z)) + Fintype.card (CohortNative z) ≤
        50 * maxPorts + 23 := by
  have h := (Finset.card_filter_le _ _ : (groups S level len start top z).card ≤
    (Finset.univ : Finset (Slot S level len start top)).card)
  rw [Finset.card_univ] at h
  have hM := (cohort_room_link_budgets S level len start top maxPorts hS).2.2.1
  have hGroup : (groups S level len start top z).card ≤ 2 * maxPorts := h.trans hM
  simp only [CohortNative, Fintype.card_coe, CohortSize, Room, Link, Fintype.card_sum, Fintype.card_fin]
  omega

end ContinuousRectangleTilings.LiteralCohortTags

