import Theorems.RectangleTilingsDirectionalFreeCollector
import Theorems.RectangleTilingsBoxSubdivision

/-! The period cuts cover the whole movie and retain every reserved band. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings

def EventInterval.isCutCell (A : EventInterval) (cuts : Finset ℤ) : Prop :=
  A.lower ∈ cuts ∧ A.upper ∈ cuts ∧ A.lower < A.upper ∧
    ∀ z ∈ cuts, ¬ (A.lower < z ∧ z < A.upper)

/-- The actual film is split at a bounded number of literal cuts.
Every physical band and reserved processor interval is one full cell,
so subsequent concatenation leaves each of those regions intact. -/
theorem exists_periodicMovieCutGrid {ι : Type*} (I : Finset ι)
    (band : ι → EventInterval) (start finish : ℤ) (M : ℕ+) (hFinish : finish ≡ start [ZMOD (M : ℤ)])
    (hBand : ∀ p ∈ I, start ≤ (band p).lower ∧ (band p).lower < (band p).upper ∧ (band p).upper ≤ finish)
    (hPhase : ∀ p ∈ I, (band p).lower ≡ start [ZMOD (M : ℤ)] ∧ (band p).upper ≡ start [ZMOD (M : ℤ)])
    (hApart : (I : Set ι).Pairwise fun p q => (band p).Separated (band q)) :
    ∃ cuts : Finset ℤ,
      start ∈ cuts ∧ finish ∈ cuts ∧ cuts.card ≤ 2 * I.card + 2 ∧
      (∀ p ∈ I, (band p).isCutCell cuts) ∧
      (∀ A : EventInterval, A.isCutCell cuts → (M : ℕ) ∣ A.width) ∧
      ∀ z : ℤ, start ≤ z → z < finish → ∃ A : EventInterval, A.isCutCell cuts ∧ A.lower ≤ z ∧ z < A.upper := by
  classical
  let cuts := insert start (insert finish (I.image (fun p => (band p).lower) ∪ I.image (fun p => (band p).upper)))
  have hStart : start ∈ cuts := Finset.mem_insert_self _ _
  have hFinishMem : finish ∈ cuts := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hLo (p : ι) (hp : p ∈ I) : (band p).lower ∈ cuts :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)))
  have hHi (p : ι) (hp : p ∈ I) : (band p).upper ∈ cuts :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)))
  have hRead (z : ℤ) (hz : z ∈ cuts) :
      z = start ∨ z = finish ∨ ∃ p ∈ I, z = (band p).lower ∨ z = (band p).upper := by
    rcases Finset.mem_insert.mp hz with h | h
    · exact Or.inl h
    rcases Finset.mem_insert.mp h with h | h
    · exact Or.inr (Or.inl h)
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨p, hp, he⟩ := Finset.mem_image.mp h
      exact Or.inr (Or.inr ⟨p, hp, Or.inl he.symm⟩)
    · obtain ⟨p, hp, he⟩ := Finset.mem_image.mp h
      exact Or.inr (Or.inr ⟨p, hp, Or.inr he.symm⟩)
  have hN : cuts.card ≤ 2 * I.card + 2 := by
    let U := I.image (fun p => (band p).lower) ∪ I.image (fun p => (band p).upper)
    have ha : cuts.card ≤ (insert finish U).card + 1 := Finset.card_insert_le _ _
    have hb := Finset.card_insert_le finish U
    have hc : U.card ≤ I.card + I.card := (Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    omega
  have hCutPhase (z : ℤ) (hz : z ∈ cuts) : z ≡ start [ZMOD (M : ℤ)] := by
    rcases hRead z hz with rfl | rfl | ⟨p, hp, (rfl | rfl)⟩
    · rfl
    · exact hFinish
    · exact (hPhase p hp).1
    · exact (hPhase p hp).2
  refine ⟨cuts, hStart, hFinishMem, hN, ?_, ?_, ?_⟩
  · intro p hp
    refine ⟨hLo p hp, hHi p hp, (hBand p hp).2.1, ?_⟩
    intro z hz hZ
    obtain ⟨hBL, hPos, hBU⟩ := hBand p hp
    rcases hRead z hz with rfl | rfl | ⟨q, hq, hQ⟩
    · omega
    · omega
    · by_cases he : p = q
      · subst q
        rcases hQ with h | h <;> omega
      · have hSep := hApart hp hq he
        have hOrd := (band q).ordered
        rcases hSep with h | h <;> rcases hQ with hh | hh <;> omega
  · intro A hA
    apply Int.natCast_dvd_natCast.mp
    rw [A.width_cast]
    exact Int.modEq_iff_dvd.mp ((hCutPhase _ hA.1).trans (hCutPhase _ hA.2.1).symm)
  · intro z hz hz'
    let G (_ : Fin 1) : Finset ℤ := cuts
    let point : Site 1 := fun _ => z
    obtain ⟨C, hC, hU⟩ := HalfOpenLatticeBox.exists_gridCell_containing G point
      (fun _ => ⟨start, hStart, hz⟩) (fun _ => ⟨finish, hFinishMem, hz'⟩)
    let A : EventInterval := ⟨C.lower 0, C.upper 0, (hC 0).2.2.1.le⟩
    refine ⟨A, ?_, (hU 0).1, (hU 0).2⟩
    exact ⟨(hC 0).1, (hC 0).2.1, (hC 0).2.2.1, (hC 0).2.2.2⟩

end ContinuousRectangleTilings

