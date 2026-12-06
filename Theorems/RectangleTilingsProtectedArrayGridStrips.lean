import Theorems.RectangleTilingsProtectedNeutralArrayRooms
import Theorems.RectangleTilingsArrayGridStripCompiler
import Theorems.RectangleTilingsOutsideArrayEndpoints

/-! Spatially join protected neutral rows and literal waiting rows. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

/-- Once the active neutral rows have been compiled jointly, their
protected ports are kept verbatim while waiting/zero rows and actual
array carrier keys are assembled over the complete grid partition. -/
theorem exists_indexedProtectedArrayGridJoin {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    {ι : Type} (I : Finset ι) (a : ι → Atom P) (B : HalfOpenLatticeBox 3) (axis : Fin 3)
    (width rows : ℕ) (label : ι → Fin rows) (mode : Fin rows → Option ℕ)
    (start : ℤ) (H : ℕ) (A Z : Fin rows → ArrayBoundary P movie scale)
    (ports : Fin rows → Finset (Site 4)) (hScale : 0 < scale) (hWidth : 0 < width)
    (hOuter : B.upper axis = B.lower axis + (rows : ℤ) * (width : ℤ))
    (hA : ∀ q, (A q).carriers = if (mode q).isSome then ∅ else
      (I.filter fun p => label p = q).image (fun p => (a p).carrier))
    (hZ : ∀ q, (Z q).carriers = (I.filter fun p => label p = q).image (fun p => (a p).carrier))
    (hReadA : ∀ q p, p ∈ I.filter (fun p => label p = q) → mode q = none →
      (A q).height (a p).carrier = (a p).height)
    (hReadZ : ∀ q p, p ∈ I.filter (fun p => label p = q) →
      (Z q).height (a p).carrier = (mode q).getD (a p).height)
    (hStages : ∀ q, PositiveArrayStage (arrayGridStrip B axis width q.val).finsetCells
      (A q) (Z q) (ports q) start H) :
    ∃ Aall Zall : ArrayBoundary P movie scale,
      Aall.carriers = (I.filter fun p => mode (label p) = none).image (fun p => (a p).carrier) ∧
      Zall.carriers = I.image (fun p => (a p).carrier) ∧
      (∀ p ∈ I, mode (label p) = none → Aall.height (a p).carrier = (a p).height) ∧
      (∀ p ∈ I, Zall.height (a p).carrier = (mode (label p)).getD (a p).height) ∧
      PositiveArrayStage B.finsetCells Aall Zall (Finset.univ.biUnion ports) start H := by
  let C (q : Fin rows) := arrayGridStrip B axis width q.val
  let row (q : Fin rows) := I.filter fun p => label p = q
  let key (p : ι) := (a p).carrier
  obtain ⟨Aall, Zall, hAllIn, hAllOut, hHA, hHZ, hStage⟩ :=
    PositiveArrayStage.exists_spatialBiUnion (Finset.univ : Finset (Fin rows)) (fun q => (C q).finsetCells)
      A Z ports (fun {_} _ {_} _ hn => arrayGridStrips_pairwiseDisjoint B axis width rows hn)
      hScale (fun q _ => hStages q)
  have hCover : (Finset.univ : Finset (Fin rows)).biUnion (fun q => (C q).finsetCells) = B.finsetCells :=
    arrayGridStrips_cover B axis width rows hWidth hOuter
  rw [hCover] at hStage
  refine ⟨Aall, Zall, ?_, ?_, ?_, ?_, hStage⟩
  · rw [hAllIn]
    ext u
    constructor
    · intro hu
      obtain ⟨q, _, hu⟩ := Finset.mem_biUnion.mp hu
      rw [hA q] at hu
      cases he : mode q with
      | none =>
        have hh : u ∈ (row q).image key := by simpa only [he, Option.isSome_none, Bool.false_eq_true, if_false] using hu
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hh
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
    have hMem : key p ∈ (A (label p)).carriers := by
      rw [hA (label p), hm]
      simpa only [Option.isSome_none, Bool.false_eq_true, if_false] using Finset.mem_image_of_mem key hr
    exact (hHA (label p) (Finset.mem_univ _) _ hMem).trans (hReadA (label p) p hr hm)
  · intro p hp
    have hr : p ∈ row (label p) := Finset.mem_filter.mpr ⟨hp, rfl⟩
    have hMem : key p ∈ (Z (label p)).carriers := by rw [hZ (label p)]; exact Finset.mem_image_of_mem key hr
    exact (hHZ (label p) (Finset.mem_univ _) _ hMem).trans (hReadZ (label p) p hr)

end ContinuousRectangleTilings.ProjectedArray
