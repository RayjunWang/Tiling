import Theorems.RectangleTilingsNeutralArrayRowStages

/-! Phase compatibility of the literal array keys at a movie cut. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem carriers_eq_image_of_indexed {ι : Type*} (A : ArrayBoundary P movie scale)
    (I : Finset ι) (a : ι → ArrayCarrier P)
    (hCard : A.carriers.card = I.card)
    (hInjective : Set.InjOn a (I : Set ι))
    (hRead : ∀ j ∈ I, a j ∈ A.carriers) :
    A.carriers = I.image a := by
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    exact hRead j hj
  · exact le_of_eq (hCard.trans (Finset.card_image_of_injOn hInjective).symm)

/-- The actual interfaces agree once their indexed carrier keys and
height residues agree. The cardinality accounts for every key. -/
theorem PhaseMatched.of_indexed {ι : Type*} {M : ℕ} {A B : ArrayBoundary P movie scale}
    (I : Finset ι) (a : ι → ArrayCarrier P) (hInj : Set.InjOn a (I : Set ι))
    (hCA : A.carriers.card = I.card) (hCB : B.carriers.card = I.card)
    (hA : ∀ j ∈ I, a j ∈ A.carriers) (hB : ∀ j ∈ I, a j ∈ B.carriers)
    (hPhase : ∀ j ∈ I, Nat.ModEq M (A.height (a j)) (B.height (a j))) :
    PhaseMatched M A B := by
  have ha := A.carriers_eq_image_of_indexed I a hCA hInj hA
  have hb := B.carriers_eq_image_of_indexed I a hCB hInj hB
  refine ⟨ha.trans hb.symm, ?_⟩
  intro p hp
  rw [ha] at hp
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
  exact hPhase j hj

end ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

