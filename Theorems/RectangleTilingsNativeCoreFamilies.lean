import Theorems.RectangleTilingsNativeCorePrefix

/-! Exact finite families of native and regular periodic core bricks. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- Keep every literal constituent of a finite collection of disjoint
periodic covers. The canonical list size is their sum. -/
def CohortCoreCover.biUnion {I : Type*} {M width : ℕ} (S : Finset I)
    (U : I → Finset (Site 3)) (C : ∀ t : ↥S, CohortCoreCover M width (U t))
    (hDis : (S : Set I).PairwiseDisjoint U) : CohortCoreCover M width (S.biUnion U) := by
  classical
  let V := (t : ↥S) × Fin (C t).count
  refine CohortCoreCover.ofIndexed (ι := V) (fun x => (C x.1).box x.2)
    (fun x => (C x.1).fat x.2) (fun x => (C x.1).periodic x.2) ?_ ?_
  · rintro ⟨t, u⟩ ⟨s, v⟩ h
    by_cases ht : t = s
    · subst s
      exact (C t).disjoint (fun he => h (by cases he; rfl))
    · exact (hDis t.property s.property (fun he => ht (Subtype.ext he))).mono
        ((C t).box_subset u) ((C s).box_subset v)
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨t, u⟩, hx⟩
      exact ⟨t, t.property, (C t).box_subset u hx⟩
    · rintro ⟨t, ht, hx⟩
      let u : ↥S := ⟨t, ht⟩
      change x ∈ U u at hx
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp ((C u).cover.symm ▸ hx)
      exact ⟨⟨u, v⟩, hv⟩

end ContinuousRectangleTilings
