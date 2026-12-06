import Theorems.RectangleTilingsTransverseStreamParking
import Theorems.RectangleTilingsRecodingGroupClips
import Theorems.RectangleTilingsParkedStreamGapJoin

/-! Straight continuations through the phases preceding or following a recoding. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace ContinuousRectangleTilings

/-- Any intermediate state can mix the original and parked positions.
Only one position per stream is active. The mixed state keeps pairwise
separation and separation from every continuing physical obstacle. -/
theorem streamLanes_mixed_separation {ι κ : Type*}
    (I : Finset ι) (J : Finset κ) (source parked : ι → HalfOpenLatticeBox 3)
    (obstacle : κ → HalfOpenLatticeBox 3) (gap : ℤ)
    (hSource : (I : Set ι).Pairwise fun p q => (source p).SeparatedBy (source q) gap)
    (hPark : (I : Set ι).Pairwise fun p q => (parked p).SeparatedBy (parked q) gap)
    (hCross : ∀ p ∈ I, ∀ q ∈ I, (parked p).SeparatedBy (source q) gap)
    (hOldObstacles : ∀ p ∈ I, ∀ q ∈ J, (source p).SeparatedBy (obstacle q) gap)
    (hNewObstacles : ∀ p ∈ I, ∀ q ∈ J, (parked p).SeparatedBy (obstacle q) gap)
    (done : ι → Prop) [DecidablePred done] :
    let live p := if done p then parked p else source p
    ((I : Set ι).Pairwise fun p q => (live p).SeparatedBy (live q) gap) ∧
      ∀ p ∈ I, ∀ q ∈ J, (live p).SeparatedBy (obstacle q) gap := by
  intro live
  constructor
  · intro p hp q hq hpq
    change p ∈ I at hp
    change q ∈ I at hq
    by_cases hp' : done p <;> by_cases hq' : done q
    · simpa only [live, if_pos hp', if_pos hq'] using hPark hp hq hpq
    · simpa only [live, if_pos hp', if_neg hq'] using hCross p hp q hq
    · obtain ⟨j, h⟩ := hCross q hq p hp
      have h' : (source p).SeparatedBy (parked q) gap := ⟨j, h.symm⟩
      simpa only [live, if_neg hp', if_pos hq'] using h'
    · simpa only [live, if_neg hp', if_neg hq'] using hSource hp hq hpq
  · intro p hp q hq
    by_cases hp' : done p
    · simpa only [live, if_pos hp'] using hNewObstacles p hp q hq
    · simpa only [live, if_neg hp'] using hOldObstacles p hp q hq

/-- A full straight lane between actual exposed clips has a positive
tiling. Any number of intermediate phase slabs can lie between its
endpoints, provided the full cut-to-cut length is periodic. -/
theorem TwoAxisCondition.exists_streamJoinAtCuts_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie normal : Fin 4) (hne : normal ≠ movie) :
    ∃ minimum : ℕ, 0 < minimum ∧
      ∀ (M : ℕ), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) → ∀ (F : HalfOpenLatticeBox 3),
      (∀ j, F.lower j ≤ F.upper j) →
      (∀ j, movie.succAbove j ≠ normal → (minimum : ℤ) ≤ F.upper j - F.lower j) →
      (∀ j, movie.succAbove j = normal → (M : ℤ) ∣ F.upper j - F.lower j) →
      ∀ (start finish : ℤ) (before after : ℕ), start + (before : ℤ) ≤ finish →
        start ≡ finish [ZMOD (M : ℤ)] → Nat.ModEq M before after →
      FiniteRegionTiling P (extrudedRegion movie (start + (before : ℤ))
        ((finish - (start + (before : ℤ))).toNat + after) F.finsetCells) := by
  obtain ⟨minimum, hMin, fill⟩ := hP.exists_originalStreamJoin_four movie normal hne
  refine ⟨minimum, hMin, ?_⟩
  intro M hM F hOrdered hWide hPer start finish before after hFit hPhase hWidth
  have hLe : start ≤ finish := by omega
  let H := (finish - start).toNat
  have hH : (H : ℤ) = finish - start := Int.toNat_of_nonneg (sub_nonneg.mpr hLe)
  have hPeriod : M ∣ H := by
    apply Int.natCast_dvd_natCast.mp
    rw [hH]
    exact Int.modEq_iff_dvd.mp hPhase
  have hBefore : before ≤ H := Int.ofNat_le.mp (by omega)
  have hCut : start + (H : ℤ) = finish := by omega
  have hTail : start + (before : ℤ) + ((H - before : ℕ) : ℤ) = finish := by
    rw [Nat.cast_sub hBefore]
    omega
  have hLen : H - before = (finish - (start + (before : ℤ))).toNat := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_sub hBefore, Int.toNat_of_nonneg (sub_nonneg.mpr hFit)]
    omega
  have hJoin := (fill M hM F hOrdered hWide hPer start H before after hBefore hPeriod hWidth).2
  change FiniteRegionTiling P
    (extrudedRegion movie (start + (before : ℤ)) (H - before) F.finsetCells ∪
      extrudedRegion movie (start + (H : ℤ)) after F.finsetCells) at hJoin
  rw [hCut] at hJoin
  have cover := (extrudedRegion_append movie F.finsetCells (start + (before : ℤ)) (H - before) after).2
  rw [hTail] at cover
  rw [← hLen, ← cover]
  exact hJoin


/-- An output clip, a periodic middle gap and the complementary input
clip form one literal positively tiled lane. -/
theorem TwoAxisCondition.exists_streamClipBridge_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie normal : Fin 4) (hne : normal ≠ movie) :
    ∃ minimum : ℕ, 0 < minimum ∧
      ∀ (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) (F : HalfOpenLatticeBox 3),
        (∀ j, F.lower j ≤ F.upper j) →
        (∀ j, movie.succAbove j ≠ normal → (minimum : ℤ) ≤ F.upper j - F.lower j) →
        (∀ j, movie.succAbove j = normal → (M : ℤ) ∣ F.upper j - F.lower j) →
        ∀ (face : ℤ) (before gap after : ℕ), M ∣ gap → M ∣ before + after →
        let old := extrudedRegion movie (face - (before : ℤ)) before F.finsetCells
        let middle := extrudedRegion movie face gap F.finsetCells
        let next := extrudedRegion movie (face + (gap : ℤ)) after F.finsetCells
        Disjoint old middle ∧ Disjoint (old ∪ middle) next ∧
          FiniteRegionTiling P ((old ∪ middle) ∪ next) := by
  obtain ⟨minimum, hMin, fill⟩ := hP.exists_originalStreamJoin_four movie normal hne
  refine ⟨minimum, hMin, ?_⟩
  intro M hM F hF hWide hPer face before gap after hGap hSum old middle next
  let start := face - (before : ℤ)
  have hA := extrudedRegion_append movie F.finsetCells start before gap
  have hB := extrudedRegion_append movie F.finsetCells start (before + gap) after
  have hCut₁ : start + (before : ℤ) = face := by dsimp only [start]; ring
  have hCut₂ : start + ((before + gap : ℕ) : ℤ) = face + (gap : ℤ) := by
    rw [Nat.cast_add, ← add_assoc, hCut₁]
  rw [hCut₁] at hA
  rw [hCut₂, ← hA.2] at hB
  refine ⟨hA.1, hB.1, ?_⟩
  change FiniteRegionTiling P
    ((extrudedRegion movie start before F.finsetCells ∪ extrudedRegion movie face gap F.finsetCells) ∪
      extrudedRegion movie (face + (gap : ℤ)) after F.finsetCells)
  rw [hB.2]
  have hDiv : M ∣ (before + gap) + after := by
    rw [show (before + gap) + after = (before + after) + gap by omega]
    exact dvd_add hSum hGap
  have h := (fill M hM F hF hWide hPer start ((before + gap) + after) 0 0 (Nat.zero_le _)
    hDiv (Nat.ModEq.refl _)).2
  have hEmpty (s : ℤ) : extrudedRegion movie s 0 F.finsetCells = ∅ := by
    ext u
    rw [mem_extrudedRegion]
    simp only [Nat.cast_zero, add_zero, Finset.notMem_empty, iff_false]
    rintro ⟨lo, hi, _⟩
    omega
  simpa only [Nat.cast_zero, add_zero, Nat.sub_zero, hEmpty, Finset.union_empty] using h

end ContinuousRectangleTilings
