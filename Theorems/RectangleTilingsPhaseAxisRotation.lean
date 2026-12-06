import Theorems.RectangleTilingsReindexFiniteCharge
import Theorems.RectangleTilingsPhaseCapWrapperCharge

/-! Move any base axis to the distinguished normal of the cap charts. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {m n : ℕ}

theorem reindexRegion_union (e : Fin m ≃ Fin n) (U V : Finset (Site n)) :
    reindexRegion e (U ∪ V) = reindexRegion e U ∪ reindexRegion e V := by
  ext u
  simp only [mem_reindexRegion, Finset.mem_union]

theorem reindexRegion_biUnion {ι : Type*} (e : Fin m ≃ Fin n) (I : Finset ι) (U : ι → Finset (Site n)) :
    reindexRegion e (I.biUnion U) = I.biUnion (fun p => reindexRegion e (U p)) := by
  ext u
  simp only [mem_reindexRegion, Finset.mem_biUnion]

theorem HalfOpenLatticeBox.reindex_axisSlab (B : HalfOpenLatticeBox n) (e : Fin m ≃ Fin n)
    (i : Fin n) (lo hi : ℤ) :
    (B.axisSlab i lo hi).reindex e = (B.reindex e).axisSlab (e.symm i) lo hi := by
  apply HalfOpenLatticeBox.ext <;> funext j
  all_goals
    by_cases h : j = e.symm i
    · subst j
      have he : e (e.symm i) = i := e.apply_symm_apply i
      simp only [HalfOpenLatticeBox.axisSlab, HalfOpenLatticeBox.reindex, Function.update_self]
      first
      | change Function.update B.lower i lo (e (e.symm i)) = lo
      | change Function.update B.upper i hi (e (e.symm i)) = hi
      rw [he, Function.update_self]
    · have h' : e j ≠ i := fun he => h (e.injective (he.trans (e.apply_symm_apply i).symm))
      simp [HalfOpenLatticeBox.axisSlab, HalfOpenLatticeBox.reindex, Function.update_of_ne h, Function.update_of_ne h']

theorem HalfOpenLatticeBox.IsNestedIn.reindex {A B : HalfOpenLatticeBox n}
    (h : A.IsNestedIn B) (e : Fin m ≃ Fin n) :
    (A.reindex e).IsNestedIn (B.reindex e) := fun j => h (e j)

theorem HalfOpenLatticeBox.SeparatedBy.reindex {A B : HalfOpenLatticeBox n} {g : ℤ}
    (h : A.SeparatedBy B g) (e : Fin m ≃ Fin n) :
    (A.reindex e).SeparatedBy (B.reindex e) g := by
  obtain ⟨j, hJ⟩ := h
  refine ⟨e.symm j, ?_⟩
  simpa [HalfOpenLatticeBox.reindex] using hJ

theorem phaseCaps_reindex (e : Fin 3 ≃ Fin 3) (B : HalfOpenLatticeBox 3) (i : Fin 3) (lo hi : ℤ) :
    reindexRegion e (phaseCapCells B i lo hi) = phaseCapCells (B.reindex e) (e.symm i) lo hi := by
  unfold phaseCapCells
  rw [reindexRegion_union, ← HalfOpenLatticeBox.reindex_finsetCells, ← HalfOpenLatticeBox.reindex_finsetCells,
    B.reindex_axisSlab, B.reindex_axisSlab]
  have hl : (B.reindex e).lower (e.symm i) = B.lower i := by simp [HalfOpenLatticeBox.reindex]
  have hu : (B.reindex e).upper (e.symm i) = B.upper i := by simp [HalfOpenLatticeBox.reindex]
  rw [hl, hu]

/-- A cap of arbitrary orientation becomes exactly the original
first-coordinate prism after swapping its axis with zero. -/
theorem phaseCapPrism_reindex (B : HalfOpenLatticeBox 3) (i : Fin 3) (start : ℤ) (height : ℕ) :
    let e := Equiv.swap (0 : Fin 3) i
    (B.axisSlab i start (start + (height : ℤ))).reindex e =
      tailPrismBox start height (tailLatticeBox (B.reindex e)) := by
  intro e
  have he : e.symm i = 0 := by simp [e]
  rw [B.reindex_axisSlab, he, tailPrismBox_tailLatticeBox]

end ContinuousRectangleTilings

