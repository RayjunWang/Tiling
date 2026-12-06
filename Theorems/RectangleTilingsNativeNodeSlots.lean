import Theorems.RectangleTilingsActualJointNativeEventGuards

/-! Exact at-most-two physical branches in each event native node. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

variable {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)

def nativeNodeSlots (v : ↥S) : Finset (Slot S level len start top) := by
  classical
  exact Finset.univ.filter fun t => eventOwner S level len start top t = v

theorem mem_nativeNodeSlots {v : ↥S} {t : Slot S level len start top} :
    t ∈ nativeNodeSlots S level len start top v ↔ eventOwner S level len start top t = v := by
  classical
  simp [nativeNodeSlots]

/-- Both directions of the physical tag-to-native-exit relation. The
same owner cannot have two branches with the same physical normal. -/
theorem nativeNodeSlots_modes (v : ↥S) :
    let J := ↥(nativeNodeSlots S level len start top v)
    let n (t : J) := axis S level len start top t.val
    (∀ j, (eventMode S level len start top v.val).hasExit j ↔ ∃ t : J, n t = j) ∧
      Function.Injective n ∧ Fintype.card J ≤ 2 := by
  classical
  intro J n
  have hOwn (t : J) : eventOwner S level len start top t.val = v :=
    (mem_nativeNodeSlots S level len start top).mp t.property
  have hIn : Function.Injective n := by
    intro t u h
    apply Subtype.ext
    exact eventOwner_axis_injective S level len start top t.val u.val ((hOwn t).trans (hOwn u).symm) h
  have hBound (t : J) : (n t : ℕ) < 2 := by
    have h := axis_ne_vertical S level len start top t.val
    have hh : n t ≠ 2 := h
    omega
  refine ⟨?_, hIn, ?_⟩
  · intro j
    constructor
    · intro hj
      have tag (b : Bool) (ht : (v.val, b) ∈ tags S level len start top) :
          ∃ t : J, n t = (if b then 0 else 1) := by
        let t : Slot S level len start top := ⟨(v.val, b), ht⟩
        have he : eventOwner S level len start top t = v := Subtype.ext rfl
        exact ⟨⟨t, (mem_nativeNodeSlots S level len start top).mpr he⟩, rfl⟩
      have hKind : j = 0 ∨ j = 1 := by
        have h : ∀ k : Fin 3, k ≠ 2 → k = 0 ∨ k = 1 := by decide
        exact h j (OpenCornerExteriorMode.hasExit_ne_vertical hj)
      rcases hKind with rfl | rfl
      · have hEnding : (v.val, true) ∈ tags S level len start top := by
          by_contra he
          by_cases hs : (v.val, false) ∈ tags S level len start top <;>
            simp [eventMode, he, hs, OpenCornerExteriorMode.hasExit] at hj
        exact tag true hEnding
      · have hStarting : (v.val, false) ∈ tags S level len start top := by
          by_contra hs
          by_cases he : (v.val, true) ∈ tags S level len start top <;>
            simp [eventMode, he, hs, OpenCornerExteriorMode.hasExit] at hj
        exact tag false hStarting
    · rintro ⟨t, rfl⟩
      have h := eventMode_hasExit S level len start top t.val
      rw [hOwn t] at h
      exact h
  · let map : J → Fin 2 := fun t => ⟨(n t : ℕ), hBound t⟩
    have hm : Function.Injective map := fun t u h => hIn (Fin.ext (congrArg (fun x : Fin 2 => x.val) h))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective map hm

end ContinuousRectangleTilings.LiteralCohortTags
