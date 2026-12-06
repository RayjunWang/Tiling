import Theorems.RectangleTilingsCommonTransportBlocks
import Theorems.RectangleTilingsFaceFragmentBoxes

/-! Opposite literal stream clips retain zero projected charge after phase relocation. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.latticeBoxCharge_translate_periodic_three {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) (M : ℕ) (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ M)
    (B : HalfOpenLatticeBox 3) (hB : ∀ j, B.lower j ≤ B.upper j)
    (shift : Site 3) (hShift : ∀ j, (M : ℤ) ∣ shift j) :
    finiteRegionCharge Q (B.translate shift).finsetCells = finiteRegionCharge Q B.finsetCells := by
  have hOrdered (j : Fin 3) : (B.translate shift).lower j ≤ (B.translate shift).upper j := by
    change shift j + B.lower j ≤ shift j + B.upper j
    have h := hB j
    omega
  have hLen (j : Fin 3) : latticeBoxSideLengths (B.translate shift) j = latticeBoxSideLengths B j := by
    change (shift j + B.upper j - (shift j + B.lower j)).toNat = (B.upper j - B.lower j).toNat
    congr 1
    ring
  have hAnchor (j : Fin 3) : Int.ModEq (M : ℤ) ((B.translate shift).lower j) (B.lower j) := by
    change Int.ModEq (M : ℤ) (shift j + B.lower j) (B.lower j)
    simpa only [zero_add] using (Int.modEq_zero_iff_dvd.mpr (hShift j)).add (Int.ModEq.refl (B.lower j))
  have h := hQ.finiteRegionCharge_eq_of_box_modEq_three M hM (B.translate shift).lower B.lower
    (latticeBoxSideLengths (B.translate shift)) (latticeBoxSideLengths B) hAnchor
    (fun j => (hLen j) ▸ Nat.ModEq.refl _)
  rw [runGeometryBox_sideLengths_eq _ hOrdered, runGeometryBox_sideLengths_eq _ hB] at h
  exact h

/-- An incoming prefix and the matching period tail have opposite
charge. The tail can be placed at any translate in the same absolute
phase, including an otherwise empty parking lane. -/
theorem TwoAxisCondition.periodicStreamPair_charge_zero_three {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) (M : ℕ) (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ M)
    (B : HalfOpenLatticeBox 3) (hB : ∀ j, B.lower j ≤ B.upper j)
    (movie : Fin 3) (cut : ℤ) (hCut : B.lower movie ≤ cut ∧ cut ≤ B.upper movie)
    (hPeriod : (M : ℤ) ∣ B.upper movie - B.lower movie)
    (shift : Site 3) (hShift : ∀ j, (M : ℤ) ∣ shift j) :
    let incoming := clipBoxAtFace B movie cut false
    let outgoing := (clipBoxAtFace B movie cut true).translate shift
    finiteRegionCharge Q incoming.finsetCells + finiteRegionCharge Q outgoing.finsetCells = 0 := by
  intro incoming outgoing
  let tail := clipBoxAtFace B movie cut true
  have hTail (j : Fin 3) : tail.lower j ≤ tail.upper j := by
    by_cases he : j = movie
    · subst j
      simpa only [tail, clipBoxAtFace, if_true, Function.update_self] using hCut.2
    · simpa only [tail, clipBoxAtFace, if_true, Function.update_of_ne he] using hB j
  have hDis : Disjoint incoming.finsetCells tail.finsetCells := by
    change Disjoint (clipBoxAtFace B movie cut false).finsetCells (clipBoxAtFace B movie cut true).finsetCells
    rw [clipBoxAtFace_cells _ _ _ _ hCut.1 hCut.2, clipBoxAtFace_cells _ _ _ _ hCut.1 hCut.2]
    apply Finset.disjoint_left.mpr
    intro v hva hvb
    have h₁ : v movie < cut := (Finset.mem_filter.mp hva).2
    have h₂ : cut ≤ v movie := (Finset.mem_filter.mp hvb).2
    omega
  have hCover : incoming.finsetCells ∪ tail.finsetCells = B.finsetCells := by
    change (clipBoxAtFace B movie cut false).finsetCells ∪ (clipBoxAtFace B movie cut true).finsetCells = _
    rw [clipBoxAtFace_cells _ _ _ _ hCut.1 hCut.2, clipBoxAtFace_cells _ _ _ _ hCut.1 hCut.2]
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Bool.false_eq_true, if_false, if_true]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_or_ge (v movie) cut with hh | hh
      · exact Or.inl ⟨h, hh⟩
      · exact Or.inr ⟨h, hh⟩
  have hOut : finiteRegionCharge Q outgoing.finsetCells = finiteRegionCharge Q tail.finsetCells :=
    hQ.latticeBoxCharge_translate_periodic_three M hM tail hTail shift hShift
  rw [hOut, ← finiteRegionCharge_union _ _ _ hDis, hCover]
  exact hQ.finiteRegionCharge_periodicSide_three M hM B hB movie hPeriod

end ContinuousRectangleTilings
