import Theorems.RectangleTilingsParallelArrayStripStage

/-! Match the actual carrier keys across the joint array update. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem ArrayBoundary.arrayCarrier_injOn {ι : Type*} (I : Finset ι) (a : ι → Atom P)
    (hScale : 0 < scale)
    (hDis : (I : Set ι).PairwiseDisjoint (fun p => (arrayFootprint movie (a p) scale).finsetCells)) :
    Set.InjOn (fun p => ((a p).tile, (a p).anchor)) (I : Set ι) := by
  intro p hp q hq hEq
  by_contra hn
  have hAnchor (j : ι) : (a j).anchor ∈ (arrayFootprint movie (a j) scale).finsetCells := by
    apply ((arrayFootprint movie (a j) scale).mem_finsetCells_iff _).mpr
    intro t
    change (a j).anchor t ≤ (a j).anchor t ∧
      (a j).anchor t < (a j).anchor t + ((scale * (deleteAxisBox movie (a j).tile.val t : ℕ) : ℕ) : ℤ)
    exact ⟨le_rfl, lt_add_of_pos_right _ (by exact_mod_cast Nat.mul_pos hScale (deleteAxisBox movie (a j).tile.val t).pos)⟩
  have ha : (a p).anchor = (a q).anchor := congrArg Prod.snd hEq
  have hQ : (a p).anchor ∈ (arrayFootprint movie (a q) scale).finsetCells := by rw [ha]; exact hAnchor q
  exact Finset.disjoint_left.mp (hDis hp hq hn) (hAnchor p) hQ

/-- Index the same literal arrays before and after the joint update.
Every selected array gains the normal side of its own original tile. -/
theorem exists_literalArrayTrackUpdateBoundary {ι : Type*}
    (I : Finset ι) (t : ι → ArrayTrack P) (a : ι → Atom P)
    (hScale : 0 < scale)
    (hDis : (I : Set ι).PairwiseDisjoint (fun p => (arrayFootprint movie (a p) scale).finsetCells))
    (hRead : ∀ p ∈ I, (a p).tile = (t p).source.tile ∧ (a p).height = (t p).source.height) :
    let key := fun p => ((a p).tile, (a p).anchor)
    let selected := (I.filter fun p => (t p).kind = .update).image key
    ∃ A : ArrayBoundary P movie scale,
      let Z := A.upwardBy (ArrayBoundary.incrementSelected (movie := movie) selected)
      A.carriers = I.image key ∧ Z.carriers = I.image key ∧
      (∀ p ∈ I, A.atom (key p) = a p ∧ Z.height (key p) = ((t p).after movie).height) ∧
      (∀ p ∈ A.carriers, ∃ j ∈ I, A.atom p = a j) := by
  classical
  intro key selected
  obtain ⟨A, hCounts, hAtoms, _, _, hAll⟩ := ArrayBoundary.exists_of_placed I a hScale hDis
  have hInj : Set.InjOn key (I : Set ι) := ArrayBoundary.arrayCarrier_injOn I a hScale hDis
  have hA := A.carriers_eq_image_of_indexed I key hCounts hInj (fun p hp => (hAtoms p hp).1)
  refine ⟨A, hA, hA, ?_, hAll⟩
  intro p hp
  refine ⟨(hAtoms p hp).2, ?_⟩
  have hH := (congrArg Atom.height (hAtoms p hp).2).trans (hRead p hp).2
  have hTile := (hRead p hp).1
  have hSelect : key p ∈ selected ↔ (t p).kind = .update := by
    constructor
    · intro h
      obtain ⟨q, hq, he⟩ := Finset.mem_image.mp h
      have hqr := Finset.mem_filter.mp hq
      rw [← hInj hqr.1 hp he]
      exact hqr.2
    · intro h
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, h⟩, rfl⟩
  change A.height (key p) + ArrayBoundary.incrementSelected (movie := movie) selected (key p) =
    ((t p).after movie).height
  change A.height (key p) = _ at hH
  rw [hH]
  by_cases h : (t p).kind = .update
  · have hs := hSelect.mpr h
    simp only [ArrayBoundary.incrementSelected, hs, if_pos, ArrayTrack.after, h, heightUpdate]
    change (t p).source.height + (↑((a p).tile.val movie) : ℕ) =
      (t p).source.height + (↑((t p).source.tile.val movie) : ℕ)
    rw [hTile]
  · have hs : key p ∉ selected := fun hq => h (hSelect.mp hq)
    simp [ArrayBoundary.incrementSelected, hs, ArrayTrack.after, h]

end ContinuousRectangleTilings.ProjectedArray

