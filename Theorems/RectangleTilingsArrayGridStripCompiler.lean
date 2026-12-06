import Theorems.RectangleTilingsArrayTrackMovieJoin

/-! Positively compile a whole periodic array grid partition. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

theorem exists_positiveArrayGridStrips_four (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ pad upper minScale : ℕ, 0 < pad ∧ 0 < upper ∧ 0 < minScale ∧
    ∀ scale : ℕ, minScale ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ maxCount : ℕ, ∃ gap room exportBound : ℕ,
    ∀ {ι : Type} (I : Finset ι) (a : ι → Atom P) (B : HalfOpenLatticeBox 3) (axis : Fin 3)
      (width rows : ℕ) (label : ι → Fin rows) (mode : Fin rows → Option ℕ) (start : ℤ) (H : ℕ),
    let C (q : Fin rows) := arrayGridStrip B axis width q.val
    let row (q : Fin rows) := I.filter (fun p => label p = q)
    let key := fun p => ((a p).tile, (a p).anchor)
    I.card ≤ maxCount → 0 < width → (M : ℤ) ∣ (width : ℤ) →
    B.upper axis = B.lower axis + (rows : ℤ) * (width : ℤ) →
    (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
    (∀ q j, (room : ℤ) ≤ (C q).upper j - (C q).lower j) →
    (M : ℕ) ∣ H →
    (∀ p ∈ I, (mode (label p)).getD (a p).height ≤ H) →
    (∀ p ∈ I, ∀ j, (C (label p)).lower j + (gap : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
      (arrayFootprint movie (a p) scale).upper j + (gap : ℤ) ≤ (C (label p)).upper j) →
    ((I : Set ι).Pairwise fun p q => (arrayFootprint movie (a p) scale).SeparatedBy
      (arrayFootprint movie (a q) scale) (gap : ℤ)) →
    (∀ q k, mode q = some k → 0 < k → pad ≤ k ∧ k + pad ≤ H ∧
      (∑ p ∈ row q, footprintCharge M movie (a p)) = 0) →
    Set.InjOn key (I : Set ι) →
    ∃ A Z : ArrayBoundary P movie scale, ∃ ports : Fin rows → Finset (Site 4),
      A.carriers = (I.filter fun p => mode (label p) = none).image key ∧
      Z.carriers = I.image key ∧
      (∀ p ∈ I, mode (label p) = none → A.height (key p) = (a p).height) ∧
      (∀ p ∈ I, Z.height (key p) = (mode (label p)).getD (a p).height) ∧
      PositiveArrayStage B.finsetCells A Z (Finset.univ.biUnion ports) start H ∧
      (∀ q, ports q = ∅ ∨ ∃ k : ℕ, mode q = some k ∧ 0 < k ∧
        ∃ R : GroupedArrayTopExports P M movie upper exportBound (start + (k : ℤ)) (start + (H : ℤ))
          ((C q).finsetCells \ arrayRowBase movie scale (fun j => a ((row q).equivFin.symm j).val)),
        ports q = R.region) := by
  classical
  obtain ⟨D, hD, make⟩ := exists_positiveParallelArrayStrip_four hP movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨pad, upper, minimum, hPad, hUpper, hMin, make⟩ := make M hM hDM
  refine ⟨pad, upper, minimum, hPad, hUpper, hMin, fun scale hs hPhase maxCount => ?_⟩
  obtain ⟨gap, room, exportBound, make⟩ := make scale hs hPhase maxCount
  refine ⟨gap, room, exportBound, ?_⟩
  intro ι I a B axis width rows label mode start H C row key hCount hw hWM hOuter hBP hRoom hH hFit
    hMargin hApart hNeutral hInj
  have hKeySub (q : Fin rows) : (row q : Set ι) ⊆ (I : Set ι) := Finset.filter_subset _ _
  have localPos (q : Fin rows) := make (row q) a (C q) (mode q) start H
    ((Finset.card_filter_le _ _).trans hCount) (hRoom q) (arrayGridStrip_periodic B axis M width q.val hWM hBP) hH
    (fun p hp => by
      have h := Finset.mem_filter.mp hp
      simpa only [h.2] using hFit p h.1)
    (fun p hp j => by
      have h := Finset.mem_filter.mp hp
      simpa only [h.2] using hMargin p h.1 j)
    (hApart.mono (hKeySub q)) (hNeutral q) (hInj.mono (hKeySub q))
  choose A Z ports hA hZ hReadA hReadZ hStages hPorts using localPos
  obtain ⟨Aall, Zall, hAllIn, hAllOut, hHA, hHZ, hStage⟩ :=
    PositiveArrayStage.exists_spatialBiUnion (Finset.univ : Finset (Fin rows)) (fun q => (C q).finsetCells)
      A Z ports (fun {_} _ {_} _ h => arrayGridStrips_pairwiseDisjoint B axis width rows h)
      (hMin.trans_le hs) (fun q _ => hStages q)
  have hCover : (Finset.univ : Finset (Fin rows)).biUnion (fun q => (C q).finsetCells) = B.finsetCells :=
    arrayGridStrips_cover B axis width rows hw hOuter
  rw [hCover] at hStage
  refine ⟨Aall, Zall, ports, ?_, ?_, ?_, ?_, hStage, hPorts⟩
  · rw [hAllIn]
    ext u
    constructor
    · intro hu
      obtain ⟨q, _, hu⟩ := Finset.mem_biUnion.mp hu
      rw [hA q] at hu
      cases he : mode q with
      | none =>
        have h : u ∈ (row q).image key := by simpa only [he, Option.isSome_none, Bool.false_eq_true, if_false] using hu
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
        have hm := Finset.mem_filter.mp hp
        exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hm.1, (congrArg mode hm.2).trans he⟩, rfl⟩
      | some k => simp [he] at hu
    · intro hu
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
      have hm := Finset.mem_filter.mp hp
      refine Finset.mem_biUnion.mpr ⟨label p, Finset.mem_univ _, ?_⟩
      rw [hA (label p)]
      simpa only [hm.2, Option.isSome_none, Bool.false_eq_true, if_false] using
        Finset.mem_image_of_mem key (Finset.mem_filter.mpr ⟨hm.1, rfl⟩ : p ∈ row (label p))
  · rw [hAllOut]
    ext u
    constructor
    · intro hu
      obtain ⟨q, _, hu⟩ := Finset.mem_biUnion.mp hu
      rw [hZ q] at hu
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_image_of_mem key (Finset.mem_filter.mp hp).1
    · intro hu
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
      refine Finset.mem_biUnion.mpr ⟨label p, Finset.mem_univ _, ?_⟩
      rw [hZ (label p)]
      exact Finset.mem_image_of_mem key (Finset.mem_filter.mpr ⟨hp, rfl⟩)
  · intro p hp hm
    have hr : p ∈ row (label p) := Finset.mem_filter.mpr ⟨hp, rfl⟩
    have hM : key p ∈ (A (label p)).carriers := by
      rw [hA (label p), hm]
      simpa using Finset.mem_image_of_mem key hr
    exact (hHA (label p) (Finset.mem_univ _) _ hM).trans (hReadA (label p) p hr hm)
  · intro p hp
    have hr : p ∈ row (label p) := Finset.mem_filter.mpr ⟨hp, rfl⟩
    have hM : key p ∈ (Z (label p)).carriers := by rw [hZ (label p)]; exact Finset.mem_image_of_mem key hr
    exact (hHZ (label p) (Finset.mem_univ _) _ hM).trans (hReadZ (label p) p hr)

end ContinuousRectangleTilings.ProjectedArray

