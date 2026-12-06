import Theorems.RectangleTilingsPositiveParallelArrayStrip

/-! Compose the actual array interfaces of a whole strip partition. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

/-- Execute every strip over the same movie interval. Both keys and
literal heights can be read back from the combined interface. -/
theorem exists_parallelArrayStripStage {κ ι : Type} [Fintype κ]
    (I : κ → Finset ι) (a : ι → Atom P) (B : κ → Finset (Site 3))
    (mode : κ → Option ℕ) (start : ℤ) (H : ℕ)
    (hScale : 0 < scale) (hApart : Pairwise fun j k => Disjoint (B j) (B k)) :
    let key := fun p => ((a p).tile, (a p).anchor)
    (∀ q, ∃ A Z : ArrayBoundary P movie scale, ∃ ports : Finset (Site 4),
      A.carriers = (if (mode q).isSome then ∅ else (I q).image key) ∧
      Z.carriers = (I q).image key ∧
      (∀ p ∈ I q, mode q = none → A.height (key p) = (a p).height) ∧
      (∀ p ∈ I q, Z.height (key p) = (mode q).getD (a p).height) ∧
      PositiveArrayStage (B q) A Z ports start H) →
    ∃ A Z : ArrayBoundary P movie scale, ∃ ports : κ → Finset (Site 4),
      A.carriers = Finset.univ.biUnion (fun q => if (mode q).isSome then ∅ else (I q).image key) ∧
      Z.carriers = Finset.univ.biUnion (fun q => (I q).image key) ∧
      (∀ q p, p ∈ I q → mode q = none → A.height (key p) = (a p).height) ∧
      (∀ q p, p ∈ I q → Z.height (key p) = (mode q).getD (a p).height) ∧
      PositiveArrayStage (Finset.univ.biUnion B) A Z (Finset.univ.biUnion ports) start H := by
  classical
  intro key ready
  choose A Z ports hA hZ hIn hOut hStage using ready
  obtain ⟨X, Y, hX, hY, hHeightX, hHeightY, hAll⟩ :=
    PositiveArrayStage.exists_spatialBiUnion (Finset.univ : Finset κ) B A Z ports
      (fun {_} _ {_} _ hn => hApart hn) hScale (fun q _ => hStage q)
  refine ⟨X, Y, ports, ?_, ?_, ?_, ?_, hAll⟩
  · exact hX.trans (Finset.biUnion_congr rfl (fun q _ => hA q))
  · exact hY.trans (Finset.biUnion_congr rfl (fun q _ => hZ q))
  · intro q p hp hm
    have hKey : key p ∈ (A q).carriers := by
      rw [hA q, hm]
      simpa using Finset.mem_image_of_mem key hp
    exact (hHeightX q (Finset.mem_univ _) _ hKey).trans (hIn q p hp hm)
  · intro q p hp
    have hKey : key p ∈ (Z q).carriers := by rw [hZ q]; exact Finset.mem_image_of_mem _ hp
    exact (hHeightY q (Finset.mem_univ _) _ hKey).trans (hOut q p hp)

end ContinuousRectangleTilings.ProjectedArray

