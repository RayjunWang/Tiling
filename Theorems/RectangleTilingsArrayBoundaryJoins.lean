import Theorems.RectangleTilingsArrayHeightStages

/-! Positive four-dimensional joins on a whole array boundary. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

def arrayInputPrefix {ι : Type*} (I : Finset ι) (i : Fin 4) (scale : ℕ) (start : ℤ)
    (a : ι → Atom P) : Finset (Site 4) :=
  I.biUnion fun j => extrudedRegion i start (a j).height (arrayFootprint i (a j) scale).finsetCells

def arrayOutputTail {ι : Type*} (I : Finset ι) (i : Fin 4) (scale : ℕ) (start : ℤ)
    (H : ℕ) (a : ι → Atom P) : Finset (Site 4) :=
  I.biUnion fun j => extrudedRegion i (start + ((a j).height : ℤ)) (H - (a j).height)
    (arrayFootprint i (a j) scale).finsetCells

/-- Every footprint stays at its literal anchor, and each independent
new type need only agree with its original type modulo the period. -/
theorem phaseCorrect_arrayBoundaryJoin_positive {ι : Type*} (I : Finset ι) (i : Fin 4)
    (M scale H : ℕ) (start : ℤ) (a : ι → Atom P) (after : ι → ℕ)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ M) (hH : M ∣ H)
    (hFit : ∀ j ∈ I, (a j).height ≤ H)
    (hPhase : ∀ j ∈ I, Nat.ModEq M (a j).height (after j))
    (hDisj : (I : Set ι).PairwiseDisjoint (fun j => (arrayFootprint i (a j) scale).finsetCells)) :
    let old := arrayOutputTail I i scale start H a
    let new := arrayInputPrefix I i scale (start + (H : ℤ)) (fun j => { a j with height := after j })
    Disjoint old new ∧ FiniteRegionTiling P (old ∪ new) := by
  classical
  intro old new
  let F (j : ι) := (arrayFootprint i (a j) scale).finsetCells
  let E (j : ι) := extrudedRegion i (start + ((a j).height : ℤ)) (H - (a j).height) (F j)
  let Q (j : ι) := extrudedRegion i (start + (H : ℤ)) (after j) (F j)
  change Disjoint (I.biUnion E) (I.biUnion Q) ∧
    FiniteRegionTiling P ((I.biUnion E) ∪ (I.biUnion Q))
  have hEnd (j : ι) (hj : j ∈ I) :
      start + ((a j).height : ℤ) + ((H - (a j).height : ℕ) : ℤ) = start + (H : ℤ) := by
    rw [Nat.cast_sub (hFit j hj)]
    ring
  have hsplit : (I.biUnion E) ∪ (I.biUnion Q) = I.biUnion (fun j => E j ∪ Q j) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_biUnion]
    exact ⟨fun h => h.elim (fun ⟨j, hj, he⟩ => ⟨j, hj, Or.inl he⟩)
      (fun ⟨j, hj, hq⟩ => ⟨j, hj, Or.inr hq⟩),
      fun ⟨j, hj, h⟩ => h.elim (fun he => Or.inl ⟨j, hj, he⟩) (fun hq => Or.inr ⟨j, hj, hq⟩)⟩
  have hbase (j : ι) {u : Site 4} (hu : u ∈ E j ∪ Q j) : i.removeNth u ∈ F j := by
    rcases Finset.mem_union.mp hu with hu | hu
    · exact ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2
    · exact ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2
  constructor
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨j, hj, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨k, _, hv⟩ := Finset.mem_biUnion.mp hv
    have hlow := ((mem_extrudedRegion _ _ _ _ _).mp hv).1
    have hhigh := ((mem_extrudedRegion _ _ _ _ _).mp hu).2.1
    change u i < start + ((a j).height : ℤ) + ((H - (a j).height : ℕ) : ℤ) at hhigh
    rw [hEnd j hj] at hhigh
    exact (not_lt_of_ge hlow) hhigh
  · rw [hsplit]
    apply FiniteRegionTiling.biUnion
    · intro j hj k hk hne
      exact Finset.disjoint_left.mpr fun _ hu hv =>
        Finset.disjoint_left.mp (hDisj hj hk hne) (hbase j hu) (hbase k hv)
    · intro j hj
      exact (phaseCorrect_arrayJoin_positive M i (a j) scale start H (after j)
        (hM _ (a j).tile.property) (hFit j hj) hH (hPhase j hj)).2

end ContinuousRectangleTilings.ProjectedArray

namespace ContinuousRectangleTilings

set_option maxHeartbeats 1000000 in
/-- Glue the two positive stage parts to their positive interface fill.
The persistent holes and the two outer boundaries remain reserved. -/
theorem FiniteRegionTiling.join_disjoint_stageCuts {d : ℕ} {P : Finset (Box d)}
    (L R keepL keepR joinL joinR : Finset (Site d))
    (hLR : Disjoint L R) (hkL : keepL ⊆ L) (hkR : keepR ⊆ R)
    (hjL : joinL ⊆ L) (hjR : joinR ⊆ R)
    (hL : Disjoint joinL keepL) (hR : Disjoint joinR keepR)
    (left : FiniteRegionTiling P (L \ (keepL ∪ joinL)))
    (right : FiniteRegionTiling P (R \ (keepR ∪ joinR)))
    (middle : FiniteRegionTiling P (joinL ∪ joinR)) :
    FiniteRegionTiling P ((L ∪ R) \ (keepL ∪ keepR)) := by
  let A := L \ (keepL ∪ joinL)
  let B := R \ (keepR ∪ joinR)
  have hab : Disjoint A B := hLR.mono Finset.sdiff_subset Finset.sdiff_subset
  have hac : Disjoint A (joinL ∪ joinR) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨hl, hn⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_union.mp hy with h | h
    · exact hn (Finset.mem_union_right _ h)
    · exact Finset.disjoint_left.mp hLR hl (hjR h)
  have hbc : Disjoint B (joinL ∪ joinR) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨hr, hn⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_union.mp hy with h | h
    · exact Finset.disjoint_left.mp hLR (hjL h) hr
    · exact hn (Finset.mem_union_right _ h)
  have hcover : (A ∪ B) ∪ (joinL ∪ joinR) = (L ∪ R) \ (keepL ∪ keepR) := by
    ext x
    have hkL' : x ∈ keepL → x ∈ L := fun h => hkL h
    have hkR' : x ∈ keepR → x ∈ R := fun h => hkR h
    have hjL' : x ∈ joinL → x ∈ L := fun h => hjL h
    have hjR' : x ∈ joinR → x ∈ R := fun h => hjR h
    have hd : ¬ (x ∈ L ∧ x ∈ R) := fun h => Finset.disjoint_left.mp hLR h.1 h.2
    have hdL : ¬ (x ∈ joinL ∧ x ∈ keepL) := fun h => Finset.disjoint_left.mp hL h.1 h.2
    have hdR : ¬ (x ∈ joinR ∧ x ∈ keepR) := fun h => Finset.disjoint_left.mp hR h.1 h.2
    simp only [A, B, Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [← hcover]
  exact (left.union right hab).union middle (Finset.disjoint_union_left.mpr ⟨hac, hbc⟩)

end ContinuousRectangleTilings

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

/-- Compose consecutive four-dimensional tilings across a phase-matched
array boundary, retaining their arbitrary literal protected regions. -/
theorem append_arrayStages_positive {ι : Type*} (I : Finset ι) (i : Fin 4)
    (M scale H K : ℕ) (start : ℤ) (base : Finset (Site 3)) (a : ι → Atom P) (after : ι → ℕ)
    (keepL keepR : Finset (Site 4))
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ M) (hH : M ∣ H)
    (hOld : ∀ j ∈ I, (a j).height ≤ H) (hNew : ∀ j ∈ I, after j ≤ K)
    (hPhase : ∀ j ∈ I, Nat.ModEq M (a j).height (after j))
    (hInside : ∀ j ∈ I, (arrayFootprint i (a j) scale).finsetCells ⊆ base)
    (hDisj : (I : Set ι).PairwiseDisjoint (fun j => (arrayFootprint i (a j) scale).finsetCells)) :
    let L := extrudedRegion i start H base
    let R := extrudedRegion i (start + (H : ℤ)) K base
    let joinL := arrayOutputTail I i scale start H a
    let joinR := arrayInputPrefix I i scale (start + (H : ℤ)) (fun j => { a j with height := after j })
    keepL ⊆ L → keepR ⊆ R → Disjoint joinL keepL → Disjoint joinR keepR →
    FiniteRegionTiling P (L \ (keepL ∪ joinL)) →
    FiniteRegionTiling P (R \ (keepR ∪ joinR)) →
    FiniteRegionTiling P (extrudedRegion i start (H + K) base \ (keepL ∪ keepR)) := by
  intro L R joinL joinR hkL hkR hL hR htL htR
  obtain ⟨hdis, hcover⟩ := extrudedRegion_append i base start H K
  rw [← hcover]
  have hjL : joinL ⊆ L := by
    intro u hu
    obtain ⟨j, hj, hu⟩ := Finset.mem_biUnion.mp hu
    have hp := (mem_extrudedRegion i (start + ((a j).height : ℤ)) (H - (a j).height)
      (arrayFootprint i (a j) scale).finsetCells u).mp hu
    have hEnd : start + ((a j).height : ℤ) + ((H - (a j).height : ℕ) : ℤ) = start + (H : ℤ) := by
      rw [Nat.cast_sub (hOld j hj)]
      ring
    rw [hEnd] at hp
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨by omega, hp.2.1, hInside j hj hp.2.2⟩
  have hjR : joinR ⊆ R := by
    intro u hu
    obtain ⟨j, hj, hu⟩ := Finset.mem_biUnion.mp hu
    have hp := (mem_extrudedRegion i (start + (H : ℤ)) (after j)
      (arrayFootprint i (a j) scale).finsetCells u).mp hu
    have hEnd : (after j : ℤ) ≤ K := by exact_mod_cast hNew j hj
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hp.1, by omega, hInside j hj hp.2.2⟩
  exact FiniteRegionTiling.join_disjoint_stageCuts L R keepL keepR joinL joinR hdis
    hkL hkR hjL hjR hL hR htL htR
    (phaseCorrect_arrayBoundaryJoin_positive I i M scale H start a after hM hH hOld hPhase hDisj).2

end ContinuousRectangleTilings.ProjectedArray
