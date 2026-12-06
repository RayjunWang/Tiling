import Theorems.RectangleTilingsActualCohortInputBalance
import Theorems.RectangleTilingsPhysicalTransverseComb

/-! Each actual physical cut has its exact native endpoints and one array room. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

variable {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)

abbrev CohortTerminal := Slot S level len start top ⊕ Cut S level len start top

/-- The native endpoint tags are unchanged. One distinguished room
at that same cut carries the cohort's actual output array. -/
def cohortCombMembers (z : Cut S level len start top) :
    Finset (CohortTerminal S level len start top) := by
  classical
  exact (groups S level len start top z).image Sum.inl ∪ {Sum.inr z}

@[simp] theorem inl_mem_cohortCombMembers {z : Cut S level len start top} {t : Slot S level len start top} :
    Sum.inl t ∈ cohortCombMembers S level len start top z ↔ height level len t.val = z.val := by
  classical
  simp [cohortCombMembers, mem_groups]

@[simp] theorem inr_mem_cohortCombMembers {z u : Cut S level len start top} :
    Sum.inr u ∈ cohortCombMembers S level len start top z ↔ u = z := by
  classical
  simp [cohortCombMembers]

theorem cohortCombMembers_card (z : Cut S level len start top) :
    (cohortCombMembers S level len start top z).card = (groups S level len start top z).card + 1 := by
  classical
  have hDis : Disjoint ((groups S level len start top z).image
      (Sum.inl : Slot S level len start top → CohortTerminal S level len start top)) {Sum.inr z} := by
    apply Finset.disjoint_left.mpr
    simp
  rw [cohortCombMembers, Finset.card_union_of_disjoint hDis, Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_singleton]

theorem cohortCombMembers_pairwise :
    Pairwise fun z u => Disjoint (cohortCombMembers S level len start top z) (cohortCombMembers S level len start top u) := by
  intro z u hne
  apply Finset.disjoint_left.mpr
  rintro (t | t) hz hu
  · exact hne (Subtype.ext (((inl_mem_cohortCombMembers S level len start top).mp hz).symm.trans
      ((inl_mem_cohortCombMembers S level len start top).mp hu)))
  · exact hne (((inr_mem_cohortCombMembers S level len start top).mp hz).symm.trans
      ((inr_mem_cohortCombMembers S level len start top).mp hu))

theorem cohortTerminal_count_le : Fintype.card (CohortTerminal S level len start top) ≤ 4 * S.card := by
  classical
  have hZ := Finset.card_image_le (s := tags S level len start top) (f := height level len)
  have hTags := card_tags_le S level len start top
  simp only [CohortTerminal, Fintype.card_sum, Fintype.card_coe, cuts]
  omega

end ContinuousRectangleTilings.LiteralCohortTags
