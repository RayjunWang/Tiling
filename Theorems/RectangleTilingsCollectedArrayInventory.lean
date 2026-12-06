import Theorems.RectangleTilingsStationaryArrayHold

/-! The canonical stored array state for a finite set of completed events. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {ι : Type*}

/-- Distinct event rooms identify a unique owner for every array key. -/
theorem exists_collectedInventory
    (I : Finset ι) (A : ι → ArrayBoundary P movie scale) (hScale : 0 < scale)
    (hApart : (I : Set ι).PairwiseDisjoint fun p => (A p).footprintSupport) :
    ∃ stored : ArrayBoundary P movie scale,
      stored.carriers = I.biUnion (fun p => (A p).carriers) ∧
      (∀ p ∈ I, ∀ q ∈ (A p).carriers, stored.atom q = (A p).atom q) ∧
      stored.footprintSupport = I.biUnion (fun p => (A p).footprintSupport) := by
  classical
  let carriers := I.biUnion fun p => (A p).carriers
  have atAnchor (q : ArrayCarrier P) :
      q.2 ∈ (arrayFootprint movie (⟨q.1, q.2, 0⟩ : Atom P) scale).finsetCells := by
    apply ((arrayFootprint movie (⟨q.1, q.2, 0⟩ : Atom P) scale).mem_finsetCells_iff _).mpr
    intro j
    have hSide : (0 : ℤ) < ((scale * (deleteAxisBox movie q.1.val j : ℕ) : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_pos hScale (deleteAxisBox movie q.1.val j).pos
    change q.2 j ≤ q.2 j ∧ q.2 j < q.2 j + ((scale * (deleteAxisBox movie q.1.val j : ℕ) : ℕ) : ℤ)
    exact ⟨le_rfl, by omega⟩
  have memberSupport (p : ι) (q : ArrayCarrier P) (hq : q ∈ (A p).carriers) :
      (arrayFootprint movie (⟨q.1, q.2, 0⟩ : Atom P) scale).finsetCells ⊆ (A p).footprintSupport := by
    change (arrayFootprint movie ((A p).atom q) scale).finsetCells ⊆ _
    exact Finset.subset_biUnion_of_mem (fun t => (arrayFootprint movie ((A p).atom t) scale).finsetCells) hq
  have unique {p q : ι} (hp : p ∈ I) (hq : q ∈ I) (c : ArrayCarrier P)
      (hc : c ∈ (A p).carriers) (hd : c ∈ (A q).carriers) : p = q := by
    by_contra h
    exact Finset.disjoint_left.mp (hApart hp hq h)
      (memberSupport p c hc (atAnchor c)) (memberSupport q c hd (atAnchor c))
  let height (c : ArrayCarrier P) := if h : ∃ p ∈ I, c ∈ (A p).carriers then (A h.choose).height c else 0
  have hDis : (carriers : Set (ArrayCarrier P)).PairwiseDisjoint
      (fun p => (arrayFootprint movie (⟨p.1, p.2, 0⟩ : Atom P) scale).finsetCells) := by
    intro c hc d hd hne
    obtain ⟨p, hp, hc⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨q, hq, hd⟩ := Finset.mem_biUnion.mp hd
    by_cases he : p = q
    · subst q
      exact (A p).disjoint hc hd hne
    · exact (hApart hp hq he).mono (memberSupport p c hc) (memberSupport q d hd)
  let stored : ArrayBoundary P movie scale := ⟨carriers, height, hDis⟩
  have hAtom (p : ι) (hp : p ∈ I) (c : ArrayCarrier P) (hc : c ∈ (A p).carriers) :
      stored.atom c = (A p).atom c := by
    have h : ∃ p ∈ I, c ∈ (A p).carriers := ⟨p, hp, hc⟩
    have he := unique h.choose_spec.1 hp c h.choose_spec.2 hc
    apply Atom.ext
    · rfl
    · rfl
    · change height c = (A p).height c
      simp only [height, dif_pos h, he]
  refine ⟨stored, rfl, hAtom, ?_⟩
  ext u
  simp only [footprintSupport, Finset.mem_biUnion]
  constructor
  · rintro ⟨c, hc, hu⟩
    obtain ⟨p, hp, hc⟩ := Finset.mem_biUnion.mp hc
    exact ⟨p, hp, c, hc, hAtom p hp c hc ▸ hu⟩
  · rintro ⟨p, hp, c, hc, hu⟩
    exact ⟨c, Finset.mem_biUnion.mpr ⟨p, hp, hc⟩, (hAtom p hp c hc).symm ▸ hu⟩

end ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

