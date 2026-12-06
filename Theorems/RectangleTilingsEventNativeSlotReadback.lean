import Theorems.RectangleTilingsActualStartingSlots
import Theorems.RectangleTilingsStackedCohortPlacement

/-! Reassemble the actual globally selected native tracks by their physical owner. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

variable {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)

/-- The finite global track registry is exactly the dependent union of
the tracks attached to each literal owner. -/
def nativeNodeSlotEquiv :
    (Σ v : ↥S, ↥(nativeNodeSlots S level len start top v)) ≃ Slot S level len start top where
  toFun x := x.2.val
  invFun t := ⟨eventOwner S level len start top t, ⟨t, (mem_nativeNodeSlots S level len start top).mpr rfl⟩⟩
  left_inv := by
    rintro ⟨v, t, ht⟩
    have h := (mem_nativeNodeSlots S level len start top).mp ht
    subst v
    rfl
  right_inv := fun _ => rfl

/-- The one-owner blocked-room requirement in both receiver solvers is
contained in the actual globally chosen forbidden-label finset. -/
theorem oneOwner_blockedCohortMeshLabels_subset
    (F : ↥S → HalfOpenLatticeBox 3) (mesh : ℕ) (v : ↥S) (j : Fin 3) :
    blockedCohortMeshLabels (Finset.univ : Finset Unit) (fun _ => F v) mesh j ⊆
      blockedCohortMeshLabels (Finset.univ : Finset ↥S) F mesh j := by
  intro x hx
  rw [blockedCohortMeshLabels] at hx ⊢
  obtain ⟨_, _, hx⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hx⟩

end ContinuousRectangleTilings.LiteralCohortTags
