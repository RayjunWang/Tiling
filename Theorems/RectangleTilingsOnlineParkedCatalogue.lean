import Theorems.RectangleTilingsOnlineParkedReserve

/-! The final online catalogue is derived from the actual birth choices.
Uniform counts come from the birth batches, and true charge remains the
sum of the original sources' true charges. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.OnlineParkedLedger

open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
    (C : LiteralMovieChronology start finish M) (birth : ι → Fin C.count)
    (snapshot : ℕ → ι → PeriodicMovieClip M movie)
    (hRetain : ∀ k < C.count, ∀ p, (birth p).val < k → snapshot (k + 1) p = snapshot k p)

def finalCatalogue (minimum upper terminalMin : ℕ) (bound : ℕ → ℕ) (guard : ℤ)
    (hCount : ∀ k < C.count, (bornKeys birth k).card ≤ bound k)
    (hPositive : ∀ p, 0 < (snapshot ((birth p).val + 1) p).normalLength)
    (hWidths : ∀ p, terminalMin ≤ (snapshot ((birth p).val + 1) p).width ∧
      (snapshot ((birth p).val + 1) p).width < terminalMin + (M : ℕ))
    (hTransverse : ∀ p j, j ≠ (snapshot ((birth p).val + 1) p).normal →
      (minimum : ℤ) ≤ (snapshot ((birth p).val + 1) p).footprint.upper j -
        (snapshot ((birth p).val + 1) p).footprint.lower j ∧
      (snapshot ((birth p).val + 1) p).footprint.upper j -
        (snapshot ((birth p).val + 1) p).footprint.lower j ≤ (upper : ℤ))
    (hFace : ∀ p, (snapshot ((birth p).val + 1) p).start +
      ((snapshot ((birth p).val + 1) p).width : ℤ) = C.cut ((birth p).val + 1))
    (hReady : ∀ k ≤ C.count, (activeKeys birth k : Set ι).Pairwise fun p q =>
      (snapshot k p).footprint.SeparatedBy (snapshot k q).footprint guard) :
    CollectorSourceCatalogue M movie ι minimum upper terminalMin
      (∑ k ∈ Finset.range C.count, bound k) guard where
  clip := finalClip snapshot C.count
  forward _ := true
  face p := C.cut ((birth p).val + 1)
  count_le := total_count_le_batches birth bound hCount
  normal_positive p := by
    rw [← born_clip_eq_final birth snapshot hRetain p]
    exact hPositive p
  movie_width p := by
    rw [← born_clip_eq_final birth snapshot hRetain p]
    exact hWidths p
  transverse p j hj := by
    rw [← born_clip_eq_final birth snapshot hRetain p] at hj ⊢
    exact hTransverse p j hj
  on_face p := by
    simp only [if_true]
    rw [← born_clip_eq_final birth snapshot hRetain p]
    exact hFace p
  separated p q hpq :=
    hReady C.count le_rfl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (birth p).isLt⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (birth q).isLt⟩) hpq

include hRetain in
theorem final_normalSupport (original : ι → PeriodicMovieClip M movie)
    (hBorn : ∀ p, let B := snapshot ((birth p).val + 1) p
      B.axis = (original p).axis ∧ B.normalStart = (original p).normalStart ∧
        B.normalLength = (original p).normalLength) (p : ι) :
    let F := finalClip snapshot C.count p
    F.axis = (original p).axis ∧ F.normalStart = (original p).normalStart ∧
      F.normalLength = (original p).normalLength ∧ F.phaseGroup = (original p).phaseGroup := by
  intro F
  have he := born_clip_eq_final birth snapshot hRetain p
  obtain ⟨ha, hs, hl⟩ := hBorn p
  have hA : F.axis = (original p).axis := (congrArg PeriodicMovieClip.axis he.symm).trans ha
  have hS : F.normalStart = (original p).normalStart := (congrArg PeriodicMovieClip.normalStart he.symm).trans hs
  have hL : F.normalLength = (original p).normalLength := (congrArg PeriodicMovieClip.normalLength he.symm).trans hl
  refine ⟨hA, hS, hL, ?_⟩
  apply Prod.ext
  · exact Fin.succAbove_right_injective hA
  · apply Fin.ext
    change (F.normalStart % (M : ℤ)).toNat = ((original p).normalStart % (M : ℤ)).toNat
    rw [hS]

include hRetain in
theorem final_union_trueCharge {P : Finset (Box 4)}
    (original : ι → PeriodicMovieClip M movie)
    (hBorn : ∀ p, finiteRegionCharge P (snapshot ((birth p).val + 1) p).movieCells =
      finiteRegionCharge P (original p).movieCells)
    (hOriginal : Pairwise fun p q => Disjoint (original p).movieCells (original q).movieCells)
    (hFinal : Pairwise fun p q => Disjoint (finalClip snapshot C.count p).movieCells (finalClip snapshot C.count q).movieCells) :
    finiteRegionCharge P (Finset.univ.biUnion fun p => (finalClip snapshot C.count p).movieCells) =
      finiteRegionCharge P (Finset.univ.biUnion fun p => (original p).movieCells) := by
  have hSum (A : ι → PeriodicMovieClip M movie)
      (hd : Pairwise fun p q => Disjoint (A p).movieCells (A q).movieCells) :
      finiteRegionCharge P (Finset.univ.biUnion fun p => (A p).movieCells) =
        ∑ p : ι, finiteRegionCharge P (A p).movieCells := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion (fun p _ q _ hpq => hd hpq)
  rw [hSum _ hFinal, hSum _ hOriginal]
  apply Finset.sum_congr rfl
  intro p _
  rw [← born_clip_eq_final birth snapshot hRetain p]
  exact hBorn p

end ContinuousRectangleTilings.OnlineParkedLedger
