import Theorems.RectangleTilingsStraightCarrierAlignment
import Theorems.RectangleTilingsRefineStageReserves
import Theorems.RectangleTilingsDirectionalBandFootprints

/-! Choose all foreign reserves simultaneously and restore their positive collars. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings

/-- Simultaneously align every waiting carrier, preserving separation
from each actual protected box and from all other aligned carriers. -/
theorem TwoAxisCondition.exists_phaseAlignedStraightCarrier_family_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧
    ∀ {ι κ : Type*} (I : Finset ι) (J : Finset κ) (A : HalfOpenLatticeBox 4)
      (B : ι → HalfOpenLatticeBox 4) (F : κ → HalfOpenLatticeBox 4)
      (movie target : Fin 4) (normal : ι → Fin 4) (phase : ℤ) (margin : ℕ),
      target ≠ movie →
      A.lower target ≡ phase [ZMOD (M : ℤ)] → A.upper target ≡ phase [ZMOD (M : ℤ)] →
      (∀ p ∈ I, normal p ≠ movie ∧ (B p).IsNestedIn A ∧ (∀ k, (C : ℤ) ≤ (B p).upper k - (B p).lower k) ∧
        ((M : ℤ) ∣ (B p).upper (normal p) - (B p).lower (normal p))) →
      (∀ p ∈ I, (M : ℤ) ∣ (B p).upper movie - (B p).lower movie) →
      (∀ p ∈ I, ∀ j ≠ movie, j ≠ normal p → j ≠ target →
        ((C + (M : ℕ) : ℕ) : ℤ) ≤ A.upper j - (B p).upper j) →
      (∀ p ∈ I, ((B p).lower target = A.lower target ∨
          ((C + (M : ℕ) : ℕ) : ℤ) ≤ (B p).lower target - A.lower target) ∧
        ((B p).upper target = A.upper target ∨
          ((C + (M : ℕ) : ℕ) : ℤ) ≤ A.upper target - (B p).upper target)) →
      ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) ((margin + 2 * (C + (M : ℕ)) : ℕ) : ℤ)) →
      (∀ p ∈ I, ∀ q ∈ J, (B p).SeparatedBy (F q) ((margin + (C + (M : ℕ)) : ℕ) : ℤ)) →
      ∃ E : ι → HalfOpenLatticeBox 4,
        (∀ p ∈ I, (E p).IsNestedIn A ∧ (B p).IsNestedIn (E p) ∧
          (E p).lower target ≡ phase [ZMOD (M : ℤ)] ∧ (E p).upper target ≡ phase [ZMOD (M : ℤ)] ∧
          (M : ℤ) ∣ (E p).upper movie - (E p).lower movie) ∧
        (∀ p ∈ I, (E p).lower movie = (B p).lower movie ∧ (E p).upper movie = (B p).upper movie) ∧
        ((I : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) (margin : ℤ)) ∧
        (∀ p ∈ I, ∀ q ∈ J, (E p).SeparatedBy (F q) (margin : ℤ)) ∧
        FiniteRegionTiling P ((I.biUnion fun p => (E p).finsetCells) \ (I.biUnion fun p => (B p).finsetCells)) := by
  classical
  obtain ⟨C, hC, build⟩ := hP.exists_phaseAlignedStraightCarrier_four M hM
  refine ⟨C, hC, ?_⟩
  intro ι κ I J A B F movie target normal phase margin hTarget hAL hAU hGeom hMid hSide hEnds hPair hForeign
  let D : ℕ := C + (M : ℕ)
  have hAxes : ∀ w i t : Fin 4, ∃ j, j ≠ w ∧ j ≠ i ∧ j ≠ t := by decide
  have hLocal (p : ↥I) : ∃ E : HalfOpenLatticeBox 4,
      E.IsNestedIn A ∧ (B p).IsNestedIn E ∧
      E.lower target ≡ phase [ZMOD (M : ℤ)] ∧ E.upper target ≡ phase [ZMOD (M : ℤ)] ∧
      ((M : ℤ) ∣ E.upper movie - E.lower movie) ∧
      (E.lower movie = (B p).lower movie ∧ E.upper movie = (B p).upper movie) ∧
      (∀ k, (B p).lower k - E.lower k ≤ (D : ℤ) ∧ E.upper k - (B p).upper k ≤ (D : ℤ)) ∧
      FiniteRegionTiling P (E.finsetCells \ (B p).finsetCells) := by
    obtain ⟨j, hj₁, hj₂, hj₃⟩ := hAxes movie (normal p) target
    obtain ⟨hNormal, hA, hWide, hPeriod⟩ := hGeom p p.property
    obtain ⟨E, hE, hB, hL, hU, hPeriodM, hOther, hBound, hTile⟩ :=
      build A (B p) movie (normal p) target j phase hNormal hTarget hj₁ hj₂ hj₃ hA hWide hPeriod (hMid p p.property)
        (hSide p p.property j hj₁ hj₂ hj₃) hAL hAU (hEnds p p.property).1 (hEnds p p.property).2
    exact ⟨E, hE, hB, hL, hU, hPeriodM, hOther movie hTarget.symm hj₁.symm,
      fun k => ⟨(hBound k).1.le, (hBound k).2.le⟩, hTile⟩
  choose box hPlace hInside hLo hHi hPer hMovie hBound hTile using hLocal
  let E (p : ι) : HalfOpenLatticeBox 4 := if hp : p ∈ I then box ⟨p, hp⟩ else B p
  have hRead (p : ι) (hp : p ∈ I) : E p = box ⟨p, hp⟩ := dif_pos hp
  have hExp (p : ι) (hp : p ∈ I) (j : Fin 4) :
      (B p).lower j - (E p).lower j ≤ (D : ℤ) ∧ (E p).upper j - (B p).upper j ≤ (D : ℤ) := by
    rw [hRead p hp]
    exact hBound ⟨p, hp⟩ j
  have hPairE : (I : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) (margin : ℤ) := by
    intro p hp q hq hne
    have h := hPair hp hq hne
    have he : (((margin + 2 * (C + (M : ℕ)) : ℕ) : ℤ)) = (margin : ℤ) + (D : ℤ) + (D : ℤ) := by
      simp only [D, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [he] at h
    exact h.expanded_both (hExp p hp) (hExp q hq)
  have hFE (p : ι) (hp : p ∈ I) (q : κ) (hq : q ∈ J) : (E p).SeparatedBy (F q) (margin : ℤ) := by
    have h := hForeign p hp q hq
    have he : (((margin + (C + (M : ℕ)) : ℕ) : ℤ)) = (margin : ℤ) + (D : ℤ) + 0 := by
      simp only [D, Nat.cast_add, add_zero]
    rw [he] at h
    exact h.expanded_both (hExp p hp) (fun _ => by simp)
  refine ⟨E, ?_, ?_, hPairE, hFE, ?_⟩
  · intro p hp
    rw [hRead p hp]
    exact ⟨hPlace ⟨p, hp⟩, hInside ⟨p, hp⟩, hLo ⟨p, hp⟩, hHi ⟨p, hp⟩, hPer ⟨p, hp⟩⟩
  · intro p hp
    rw [hRead p hp]
    exact hMovie ⟨p, hp⟩
  · apply FiniteRegionTiling.biUnion_relative
    · intro p hp q hq hn
      exact (hPairE hp hq hn).disjoint_finsetCells (Int.natCast_nonneg _)
    · intro p hp
      rw [hRead p hp]
      exact (hInside ⟨p, hp⟩).finsetCells_subset
    · intro p hp
      rw [hRead p hp]
      exact hTile ⟨p, hp⟩

end ContinuousRectangleTilings

